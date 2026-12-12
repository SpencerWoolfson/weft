//! Console host for `(print …)`, `(read …)`, `(println …)` and `(readln …)`.
//!
//! The net stays pure. Each of `main`'s parameters reads its own input ([`Input`]): a file, stdin,
//! or text a test gives. A `Stream` parameter is its input as whitespace-separated Nats, and EOF is
//! `(end)`. A `Lines` parameter is its input as lines of text, without the trailing newline. A `Stream`
//! result is one Nat per line. A `Lines` result is the text of each line. Any other result is
//! printed the way the runtime reads a net back.
//!
//! The input becomes part of the program: [`compile`] adds a definition, `@main.input`, that
//! applies `main` to each input as a list of literals. So both runtimes start a program the same
//! way, by expanding one definition, and need nothing console-specific (`host::threads`).

use compiler::compile_module;
use elaborator::{elaborate_sexps_in, sexp::Error};
use lang::{DataDecl, Syntax, Type};

use crate::decode::{Builder, Datum};
use crate::formats;

use net::syntax::{Program, View};
use runtime::net::{Addr, Agent, Def, Kind, NoTrace, Port, Side, Slot, Tag, Value};
use runtime::singlethread::{boot, reduce, Heap, Net};

/// Runs `src` as a console program. `input` is the text of `main`'s one parameter, or blank
/// when `main` takes none.
/// `path` only chooses the syntax: `.wf` or S-expressions (`desugar::from_path_src`).
pub fn run(path: &str, src: &str, input: &str) -> Result<String, Error> {
    let c = compile(path, src, Input::Given(&[input]))?;
    let (mut net, out) = boot(&c.program.book, c.entry);
    reduce(&mut net, &c.program.book, &mut NoTrace);
    output(&c, &net, net.heap.get(out), |p| chase(&net, p))
}

/// A console program compiled with its input, ready to run on either runtime.
pub struct Compiled {
    pub program: Program,
    /// The definition to start from: `main` itself, or `@main.input` when `main` takes input.
    pub entry: u32,
    /// `main`'s result type, which says how [`output`] prints the result.
    pub result: Type,
    /// The program's enums, so [`output`] can print a constructor by its name.
    pub datas: Vec<DataDecl>,
}

/// Where `main`'s parameters get their input, one source per parameter, in order.
#[derive(Clone, Copy)]
pub enum Input<'a> {
    /// The text of each parameter (tests, `trace`). Text given to a `main` without parameters
    /// must be blank.
    Given(&'a [&'a str]),
    /// A file for each parameter, `-` for stdin (`work/file-input.md` §4). With no files, a `main`
    /// with one parameter reads stdin. Stdin is read only when a parameter takes it, so a program
    /// without input doesn't wait for stdin to close, which in a terminal would wait for Ctrl-D.
    /// `header` says whether a CSV file's first row is a header, to skip (`--no-header` clears it).
    Files { files: &'a [String], header: bool },
    /// Values already parsed, one per parameter: what a parser makes of a file, or a test.
    Values(&'a [Datum]),
}

impl<'a> Input<'a> {
    /// These files, each CSV file with a header row.
    pub fn files(files: &'a [String]) -> Input<'a> {
        Input::Files { files, header: true }
    }

    /// Each of `params`' input as a [`Datum`], with a name for its source to put in errors.
    fn data(self, params: &[(String, Type)], syntax: Syntax) -> Result<Vec<(String, Datum)>, Error> {
        let texts: Vec<(String, String)> = match self {
            Input::Values(values) => {
                fits(params, values.len(), "values")?;
                let names = params.iter().map(|(x, _)| format!("the input of `{x}`"));
                return Ok(names.zip(values.iter().cloned()).collect());
            }
            Input::Given(texts) if params.is_empty() => {
                if texts.iter().any(|t| !t.trim().is_empty()) {
                    return Err(Error("this `main` takes no input".to_string()));
                }
                Vec::new()
            }
            Input::Given(texts) => {
                fits(params, texts.len(), "texts")?;
                let names = params.iter().map(|(x, _)| format!("the input of `{x}`"));
                names.zip(texts.iter().map(|t| t.to_string())).collect()
            }
            Input::Files { files: [], .. } if params.len() == 1 => vec![("stdin".to_string(), read_stdin()?)],
            Input::Files { files, .. } => {
                fits(params, files.len(), "files")?;
                if files.iter().filter(|f| *f == "-").count() > 1 {
                    return Err(Error("stdin can be read only once: give `-` for one parameter".to_string()));
                }
                let names = files.iter().map(|f| if f == "-" { "stdin".to_string() } else { f.clone() });
                names.zip(files.iter().map(|f| read_source(f)).collect::<Result<Vec<_>, _>>()?).collect()
            }
        };
        params.iter().zip(texts).map(|((x, ty), (source, text))| Ok((source.clone(), from_text(x, ty, syntax, self.header(), &text, &source)?))).collect()
    }
}

// A file's text as a value for `ty`. The extension picks the format: `.csv` and `.json` are read
// by `formats`, whatever the type; other text (including stdin) fills a `Stream` with its words or
// a `Lines` with its lines, and nothing else, since plain text doesn't say where values start
// and end.
fn from_text(param: &str, ty: &Type, syntax: Syntax, header: bool, text: &str, source: &str) -> Result<Datum, Error> {
    let at_source = |e: Error| Error(format!("{source}: {}", e.0));
    match ty {
        _ if source.ends_with(".csv") => formats::csv(text, header).map_err(at_source),
        _ if source.ends_with(".json") => formats::json(text).map_err(at_source),
        Type::Stream => Ok(Datum::List(text.split_whitespace().map(|w| Datum::Cell(w.to_string())).collect())),
        Type::Lines => Ok(Datum::List(text.lines().map(|l| Datum::Text(l.to_string())).collect())),
        _ => Err(Error(format!(
            "{source}: `{param}` has type `{}`, so it needs a .csv or .json file; plain text fills only a Stream or Lines",
            ty.show(syntax)
        ))),
    }
}

impl Input<'_> {
    // Whether a CSV file starts with a header row: yes, unless `--no-header` said otherwise.
    fn header(self) -> bool {
        !matches!(self, Input::Files { header: false, .. })
    }
}

// Fails unless there are as many sources as parameters, naming the first parameter without one.
fn fits(params: &[(String, Type)], given: usize, what: &str) -> Result<(), Error> {
    if let Some((name, _)) = params.get(given) {
        let one = if params.len() == 1 { "" } else { ", one per parameter" };
        return Err(Error(format!("`main`'s parameter `{name}` has no input: give {} {what}{one}, `-` for stdin", params.len())));
    }
    if given > params.len() {
        let s = if params.len() == 1 { "" } else { "s" };
        // `what` is plural ("files", "texts"); one of them drops the `s`.
        let given = if given == 1 { format!("1 {} was", &what[..what.len() - 1]) } else { format!("{given} {what} were") };
        return Err(Error(format!("`main` takes {} parameter{s}, but {given} given", params.len())));
    }
    Ok(())
}

fn read_source(path: &str) -> Result<String, Error> {
    if path == "-" {
        return read_stdin();
    }
    std::fs::read_to_string(path).map_err(|e| Error(format!("{path}: {e}")))
}

fn read_stdin() -> Result<String, Error> {
    let mut text = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut text).map_err(|e| Error(format!("stdin: {e}")))?;
    Ok(text)
}

/// Compile `src` and attach `input` to `main` (see the module comment). Natives are compiled.
pub fn compile(path: &str, src: &str, input: Input) -> Result<Compiled, Error> {
    // Desugar then elaborate: `check` enforces that `main`'s parameters can be input.
    let (fresh, sexps) = desugar::from_path_src(path, src)?;
    let syntax = Syntax::of_path(path);
    let module = elaborate_sexps_in(src, &sexps, &fresh, syntax)?;
    let Some(main) = module.defs.iter().find(|d| d.name == "main") else {
        return Err(Error("no `main` definition".to_string()));
    };
    let result = main.result.clone();
    let datas = module.datas.clone();
    let types: Vec<Type> = main.params.iter().map(|(_, ty)| ty.clone()).collect();
    let inputs = input.data(&main.params, syntax)?;

    let mut program = compile_module(module).map_err(|e| Error(e.0))?.program;
    let main = program.id("main").expect("the compiler keeps `main`");
    let entry = if inputs.is_empty() { main } else { add_input(&mut program, main, &datas, syntax, &types, &inputs)? };
    program.book.compile_natives();
    Ok(Compiled { program, entry, result, datas })
}

// Adds `@main.input = r` with the redex `@main ~ (x0 (x1 … (xk r)))`, where each `x` is one
// parameter's input built by `decode`, and returns its id. Laid out as the assembler would lay out
// that text: nodes 0 to k are the call's pairs, then the inputs' nodes in turn. `r` joins the root
// to the last call pair's right slot, so both hold a VAR to that slot.
fn add_input(
    program: &mut Program,
    main: u32,
    datas: &[DataDecl],
    syntax: Syntax,
    types: &[Type],
    inputs: &[(String, Datum)],
) -> Result<u32, Error> {
    let book = &mut program.book;
    let calls = inputs.len();
    let r = Port::var(Slot::new(Addr(calls as u32 - 1), Side::R));
    let mut builder = Builder::new(datas, syntax, &mut book.literals, calls);
    let mut call = Vec::new(); // the call's pairs: (input, next)
    for (i, (ty, (source, datum))) in types.iter().zip(inputs).enumerate() {
        let x = builder.value(ty, datum).map_err(|e| Error(format!("{source}: {}", e.0)))?;
        let next = if i + 1 < calls { Port::comb(0, 0, i as u32 + 1) } else { r };
        call.push((x, next));
    }
    let nodes = call.into_iter().chain(builder.nodes).collect();
    book.defs.push(Def { nodes, redexes: vec![(Port::new(Tag::Ref, 0, main), Port::comb(0, 0, 0))], root: r });
    program.names.push("main.input".to_string());
    Ok(book.defs.len() as u32 - 1)
}

/// Print a finished run's result `root` as `c.result` says: one Nat or line per line for a stream,
/// otherwise the value as Weft writes it (`show`), or the runtime's raw readback if the net
/// doesn't match the type. `follow` takes a port to what its wire leads to; how depends
/// on the runtime (`chase` here, `Runtime::resolve` on the multithreaded one).
pub fn output<V: View>(
    c: &Compiled,
    view: &V,
    root: Port,
    follow: impl Fn(Port) -> Port,
) -> Result<String, Error> {
    match c.result {
        Type::Stream => {
            let nums = stream(view, root, &follow, "Nat", |v| {
                (v.kind == Kind::U32).then_some(v.bits)
            })?;
            Ok(nums.iter().map(|n| format!("{n}\n")).collect())
        }
        Type::Lines => {
            let lines = stream(view, root, &follow, "String", |v| {
                v.as_string().and_then(|h| view.utf8(h.index()))
            })?;
            Ok(lines.iter().map(|s| format!("{s}\n")).collect())
        }
        _ => {
            let shown = crate::show::show(view, &follow, &c.datas, &c.result, root);
            Ok(format!("{}\n", shown.unwrap_or_else(|| c.program.readback(view, follow(root)))))
        }
    }
}

// The heads of a stream: `(head tail)` pairs ending in `*`. `item` reads one head, or says it is
// not a `what`.
fn stream<V: View, T>(
    view: &V,
    mut p: Port,
    follow: &impl Fn(Port) -> Port,
    what: &str,
    item: impl Fn(Value) -> Option<T>,
) -> Result<Vec<T>, Error> {
    let mut out = Vec::new();
    for _ in 0..10_000 {
        p = follow(p);
        match p.agent() {
            Agent::Era => return Ok(out),
            Agent::Con => {
                let head = follow(view.get(Slot::new(p.addr(), Side::L)));
                let value = (head.tag() == Tag::Val).then(|| head.value());
                let Some(x) = value.and_then(&item) else {
                    return Err(Error(format!("a stream item is not a {what}")));
                };
                out.push(x);
                p = view.get(Slot::new(p.addr(), Side::R));
            }
            _ => return Err(Error(format!("the output stream did not settle to {what}s"))),
        }
    }
    Err(Error("the output stream is longer than 10000".to_string()))
}

/// On the single-threaded runtime a wire is two VARs naming each other's slots: follow them to the
/// port at the far end.
pub fn chase<H: Heap>(net: &Net<H>, mut p: Port) -> Port {
    for _ in 0..1_024 {
        if p.tag() != Tag::Var {
            return p;
        }
        let next = net.heap.get(p.slot());
        if next == p {
            return p;
        }
        p = next;
    }
    p
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prints_a_stream_and_reads_stdin() {
        let src = "(def (main) Stream (print 1 (print 2)))";
        assert_eq!(run("test.sexpr", src, "").unwrap(), "1\n2\n");
        let src = "
            (def (main (in Stream)) Stream
              (let ((n _) (read in))
                (print (+ n 1))))
        ";
        assert_eq!(run("test.sexpr", src, "41\n").unwrap(), "42\n");
        let src = "
            (def (main (in Stream)) Stream
              (let ((a s) (read in))
                (let ((b _) (read s))
                  (print (+ a b)))))
        ";
        assert_eq!(run("test.sexpr", src, "3 4").unwrap(), "7\n");
        let src = "(def (main) Lines (println \"hi\" (println \"there\")))";
        assert_eq!(run("test.sexpr", src, "").unwrap(), "hi\nthere\n");
        let src = "
            (def (main (in Lines)) Lines
              (let ((s _) (readln in))
                (println (cat s \"!\"))))
        ";
        assert_eq!(run("test.sexpr", src, "yo\n").unwrap(), "yo!\n");
    }

    #[test]
    fn echoes_input_including_none() {
        let src = "fn main(input: Stream) -> Stream { input }";
        assert_eq!(run("t.wf", src, "").unwrap(), "");
        assert_eq!(run("t.wf", src, "3 1 4").unwrap(), "3\n1\n4\n");
        let src = "fn main(input: Lines) -> Lines { input }";
        assert_eq!(run("t.wf", src, "").unwrap(), "");
        assert_eq!(run("t.wf", src, "a b\n\nc").unwrap(), "a b\n\nc\n");
    }

    // Runs `src` with `input` on the reference runtime, as `run` does with one text.
    fn run_with(src: &str, input: Input) -> Result<String, Error> {
        let c = compile("t.sexpr", src, input)?;
        let (mut net, out) = boot(&c.program.book, c.entry);
        reduce(&mut net, &c.program.book, &mut NoTrace);
        output(&c, &net, net.heap.get(out), |p| chase(&net, p))
    }

    // Each parameter of `main` gets its own input, in order (`work/file-input.md` rec 1).
    #[test]
    fn binds_one_input_per_parameter() {
        let sub = "
            (def (main (a Stream) (b Stream)) Stream
              (let ((x _) (read a))
                (let ((y _) (read b))
                  (print (- x y)))))
        ";
        assert_eq!(run_with(sub, Input::Given(&["10", "3"])).unwrap(), "7\n");
        let mixed = "(def (main (a Stream) (b Lines) (c Stream)) Lines b)";
        assert_eq!(run_with(mixed, Input::Given(&["1", "x\ny", "2"])).unwrap(), "x\ny\n");
        assert_eq!(run_with(mixed, Input::Given(&["", "", ""])).unwrap(), "");

        // The same through files.
        let dir = std::env::temp_dir().join(format!("weft-input-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = |name: &str, text: &str| {
            let path = dir.join(name);
            std::fs::write(&path, text).unwrap();
            path.to_str().unwrap().to_string()
        };
        let files = [file("a.txt", "10 20"), file("b.txt", "3")];
        assert_eq!(run_with(sub, Input::files(&files)).unwrap(), "7\n");

        // The extension picks the format: CSV rows and a JSON array, each filling a list.
        let ages = "
            (data L (Nil) (Cons Nat L))
            (def (sum (l L)) Nat (match l ((Nil) 0) ((Cons n rest) (+ n (sum rest)))))
            (def (main (a L) (b L)) Nat (+ (sum a) (sum b)))
        ";
        let files = [file("a.csv", "age\n36\n\"85\"\n"), file("b.json", "[1, 2]")];
        assert_eq!(run_with(ages, Input::files(&files)).unwrap(), "124\n");
        // Without a header, the first row is data too.
        let one_column = [file("d.csv", "4\n5\n"), file("e.json", "[]")];
        assert_eq!(run_with(ages, Input::Files { files: &one_column, header: false }).unwrap(), "9\n");
        assert_eq!(run_with(ages, Input::files(&one_column)).unwrap(), "5\n");
        let text = [file("c.txt", "1 2")];
        let one = "(data L (Nil) (Cons Nat L)) (def (main (a L)) Nat 0)";
        assert!(run_with(one, Input::files(&text)).unwrap_err().0.ends_with("`a` has type `L`, so it needs a .csv or .json file; plain text fills only a Stream or Lines"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn says_which_input_is_wrong() {
        let err = |src: &str, input| run_with(src, input).unwrap_err().0;
        let two = "(def (main (a Stream) (b Lines)) Lines b)";
        assert_eq!(
            err(two, Input::Given(&["1"])),
            "`main`'s parameter `b` has no input: give 2 texts, one per parameter, `-` for stdin"
        );
        assert_eq!(
            err(two, Input::files(&[])),
            "`main`'s parameter `a` has no input: give 2 files, one per parameter, `-` for stdin"
        );
        let files = ["x".to_string(), "y".to_string(), "z".to_string()];
        assert_eq!(err(two, Input::files(&files)), "`main` takes 2 parameters, but 3 files were given");
        let stdin = ["-".to_string(), "-".to_string()];
        assert_eq!(err(two, Input::files(&stdin)), "stdin can be read only once: give `-` for one parameter");
        let missing = ["/no/such/weft/file".to_string(), "-".to_string()];
        assert!(err(two, Input::files(&missing)).starts_with("/no/such/weft/file: "));
        let none = "(def (main) Nat 1)";
        assert_eq!(err(none, Input::Given(&["5"])), "this `main` takes no input");
        assert_eq!(err(none, Input::files(&["a.txt".to_string()])), "`main` takes 0 parameters, but 1 file was given");
    }

    // Results print the way Weft writes them (`show`), whatever their type.
    #[test]
    fn prints_results_as_weft_writes_them() {
        let cases = [
            ("fn main() -> Nat { 1335 }", "1335"),
            ("fn main() -> W32 { 5w }", "5w"),
            ("fn main() -> (Nat, Bool, W32) { (7, false, 5w) }", "(7, false, 5w)"),
            ("fn main() -> ((Nat, Nat), Nat) { ((1, 2), 3) }", "((1, 2), 3)"),
            ("fn main() -> Vec<Vec<Nat, 2>, 2> { [[1, 2], [3, 4]] }", "[[1, 2], [3, 4]]"),
            ("fn main() -> Vec<Nat, 1> { [5] }", "[5]"),
            ("fn main() -> String { \"hi \\\"you\\\"\" }", "\"hi \\\"you\\\"\""),
            ("fn main() -> Array { set(array(3), 1, 9) }", "[0, 9, 0]"),
            ("enum List { Nil, Cons(Nat, List) } fn main() -> List { Cons(1, Cons(2, Nil)) }", "Cons(1, Cons(2, Nil))"),
            (
                "enum T { A, B(Nat), C(Nat, Bool), D(Nat, Nat, Nat) } fn main() -> Vec<T, 4> { [A, B(1), C(2, true), D(3, 4, 5)] }",
                "[A, B(1), C(2, true), D(3, 4, 5)]",
            ),
            ("enum T { C(Nat, (Nat, Nat)) } fn main() -> T { C(1, (2, 3)) }", "C(1, (2, 3))"),
            ("enum T { E(Nat, Nat, (Nat, Nat)) } fn main() -> T { E(1, 2, (3, 4)) }", "E(1, 2, (3, 4))"),
            ("enum T { F(Nat, Bool, Nat, W32) } fn main() -> T { F(1, true, 3, 4w) }", "F(1, true, 3, 4w)"),
            ("enum Opt<A> { None, Some(A) } fn main() -> Opt<(Nat, Nat)> { Some((1, 2)) }", "Some((1, 2))"),
            ("struct P { name: String, age: Nat } fn main() -> P { P { age: 36, name: \"ada\" } }", "P { name: \"ada\", age: 36 }"),
            (
                "struct Pt<A> { x: A, y: A, z: A } fn main() -> Vec<Pt<Bool>, 1> { [Pt { x: true, y: false, z: true }] }",
                "[Pt { x: true, y: false, z: true }]",
            ),
            ("fn main() -> Nat -> Nat { |x| x + 1 }", "<function>"),
        ];
        for (src, want) in cases {
            assert_eq!(run("t.wf", src, "").unwrap(), format!("{want}\n"), "{src}");
        }
    }
}
