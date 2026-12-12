//! Programs in the surface syntax (`.wf`, `work/surface-syntax.md`) against their S-expression
//! twins in `programs/`. The `.wf` files are ported from the `.sexpr` files by
//! `surface/examples/port.rs`. Each must read as exactly the same core as its twin, so every test
//! of the `.sexpr` covers the `.wf` too.

mod common;

use elaborator::elaborate_sexps;
use sexp::{Fresh, Sexp};

fn programs_dir() -> String {
    format!("{}/../../programs", env!("CARGO_MANIFEST_DIR"))
}

fn load(name: &str) -> String {
    let path = format!("{}/{name}", programs_dir());
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

// The S-expression side, made comparable: names renamed as the surface writes them, and `mark`s
// removed, since they only record which sugar an expansion came from (`(mark M e)` is `e`).
fn normalize(s: &Sexp) -> Sexp {
    match s {
        Sexp::Atom(a, pos) => Sexp::Atom(surface::surface_name(a), *pos),
        Sexp::Str(..) => s.clone(),
        Sexp::List(items, pos) => match items.as_slice() {
            [Sexp::Atom(m, _), _, body] if m == "mark" => normalize(body),
            _ => Sexp::List(items.iter().map(normalize).collect(), *pos),
        },
    }
}

fn unmarked(s: &Sexp) -> Sexp {
    match s {
        Sexp::List(items, pos) => match items.as_slice() {
            [Sexp::Atom(m, _), _, body] if m == "mark" => unmarked(body),
            _ => Sexp::List(items.iter().map(unmarked).collect(), *pos),
        },
        _ => s.clone(),
    }
}

// The core of `stem.wf` and of `stem.sexpr`, as printed text (printing ignores positions).
fn cores(stem: &str) -> (Vec<String>, Vec<String>) {
    let wf = load(&format!("{stem}.wf"));
    let sx = load(&format!("{stem}.sexpr"));
    let (fresh, from_sx) = desugar::from_src(&sx).unwrap_or_else(|e| panic!("{stem}.sexpr: {e}"));
    let from_wf = desugar::wf_to_core(&wf, &Fresh::from_stem(fresh.stem()))
        .unwrap_or_else(|e| panic!("{stem}.wf:{e}"));
    let print = |xs: Vec<Sexp>| xs.iter().map(|s| s.to_string()).collect();
    (print(from_wf.iter().map(unmarked).collect()), print(from_sx.iter().map(normalize).collect()))
}

#[test]
fn every_program_reads_as_its_twin() {
    let mut stems: Vec<String> = std::fs::read_dir(programs_dir())
        .unwrap()
        .filter_map(|e| e.unwrap().file_name().into_string().ok())
        .filter_map(|n| n.strip_suffix(".wf").map(str::to_string))
        .collect();
    stems.sort();
    assert!(stems.len() >= 34, "expected every program ported, found {}", stems.len());
    let mut differ = Vec::new();
    for stem in &stems {
        let (wf, sx) = cores(stem);
        if wf != sx {
            let first = wf.iter().zip(&sx).position(|(a, b)| a != b).unwrap_or(wf.len().min(sx.len()));
            differ.push(format!(
                "{stem}: item {first}\n  .wf:    {}\n  .sexpr: {}",
                wf.get(first).map_or("(none)", |s| s.as_str()),
                sx.get(first).map_or("(none)", |s| s.as_str())
            ));
        }
    }
    assert!(differ.is_empty(), "{} of {} differ:\n{}", differ.len(), stems.len(), differ.join("\n"));
}

// Two `.wf` programs run end to end, the way `host` runs them: same answers as their twins.
fn runs_to(stem: &str, expected: &str) {
    let wf = load(&format!("{stem}.wf"));
    let (fresh, core) = desugar::from_wf_src(&wf).unwrap_or_else(|e| panic!("{stem}.wf:{e}"));
    let module = elaborate_sexps(&wf, &core, &fresh).unwrap_or_else(|e| panic!("{stem}.wf:{e}"));
    let out = compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
    let label = out.text();
    assert_eq!(common::run_program(out.program, &label).result, expected);
}

#[test]
fn sort8_runs() {
    runs_to("sort8", "(#4u (#8u (#12u (#19u (#23u (#31u (#37u #51u)))))))");
}

#[test]
fn higher_order_runs() {
    runs_to("higher-order", "#483u");
}

// Generic enums and functions (step 6): one erased copy of `map`, `length` and `head` serves lists
// of Nats and of Bools. The `.sexpr` twin also runs on the evaluator and both runtimes.
#[test]
fn generics_run() {
    runs_to("generics", "#23u");
    assert_eq!(common::run(&load("generics.sexpr")).result, "#23u");
}

// Nested patterns compile to nested core matches (`surface/src/pattern.rs`). This runs a program
// using each kind through the checker, the evaluator and both runtimes (`common::run`), by
// printing the core the `.wf` reads as and running that.
#[test]
fn nested_patterns_run() {
    let wf = r#"
enum List { Nil, Cons(Nat, List) }

fn five() -> List { Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Nil))))) }

// Two at a time: 1*2 + 3*4 + 5.
fn pairs(xs: List) -> Nat {
    match xs {
        Cons(a, Cons(b, rest)) => a * b + pairs(rest),
        Cons(a, Nil) => a,
        Nil => 0,
    }
}

fn second_or(xs: List, d: Nat) -> Nat {
    match xs {
        Cons(_, Cons(b, _)) => b,
        _ => d,
    }
}

// `ys` is bound after `xs` was taken apart, so it is rebuilt.
fn drop_two(xs: List) -> List {
    match xs {
        Cons(_, Cons(_, r)) => r,
        ys => ys,
    }
}

fn length(xs: List) -> Nat {
    match xs {
        Nil => 0,
        Cons(_, r) => 1 + length(r),
    }
}

fn main() -> Nat {
    let (a, (b, c)) = (1, (2, 3));
    pairs(five())
        + second_or(Cons(7, Nil), 9)
        + second_or(Cons(7, Cons(8, Nil)), 9)
        + length(drop_two(Cons(1, Nil)))
        + length(drop_two(five()))
        + a + b + c
}
"#;
    let (_, core) = desugar::from_wf_src(wf).unwrap_or_else(|e| panic!("{e}"));
    let text: Vec<String> = core.iter().map(|s| s.to_string()).collect();
    // 19 + 9 + 8 + 1 + 3 + 6
    assert_eq!(common::run(&text.join("\n")).result, "#46u");
}

// Structs (work/struct.md): built by field name in any order, taken apart by `let` and by nested
// `match` patterns with `..`, generic, and inside a pair. Runs on the checker, the evaluator and
// both runtimes, as above.
#[test]
fn structs_run() {
    let wf = r#"
struct Point { x: Nat, y: Nat }
struct Both<A, B> { first: A, second: B }
enum List<T> { Nil, Cons(T, List<T>) }
enum Shape { Dot(Point), Box(Point, Point) }

fn area(s: Shape) -> Nat {
    match s {
        Dot(_) => 0,
        Box(Point { x: x0, y: y0 }, Point { x: x1, y: y1 }) => (x1 - x0) * (y1 - y0),
    }
}

fn sum_x(ps: List<Point>) -> Nat {
    match ps {
        Nil => 0,
        Cons(Point { x, .. }, rest) => x + sum_x(rest),
    }
}

fn swap(p: Both<Nat, Bool>) -> Both<Bool, Nat> {
    let Both { first, second } = p;
    Both { second: first, first: second }
}

fn main() -> Nat {
    let y = 4;
    let a = area(Box(Point { y: 1, x: 2 }, Point { x: 5, y }));
    let (Point { x, y: _ }, k) = (Point { x: 10, y: 0 }, 100);
    let Both { first: b, second: n } = swap(Both { first: 7, second: true });
    let bonus = if b { n } else { 0 };
    a + sum_x(Cons(Point { x: 1, y: 2 }, Cons(Point { x: 3, y: 4 }, Nil))) + x + k + bonus
}
"#;
    let (_, core) = desugar::from_wf_src(wf).unwrap_or_else(|e| panic!("{e}"));
    let text: Vec<String> = core.iter().map(|s| s.to_string()).collect();
    // 9 + 4 + 10 + 100 + 7
    assert_eq!(common::run(&text.join("\n")).result, "#130u");
}

// A `.wf` program's errors show types, quantities and code in the surface syntax; the same
// program as S-expressions keeps the core's (`lang::Syntax`).
#[test]
fn errors_follow_the_input_syntax() {
    let wf_error = |src: &str| {
        let (fresh, core) = desugar::from_wf_src(src).unwrap_or_else(|e| panic!("{e}"));
        elaborator::elaborate_sexps_in(src, &core, &fresh, lang::Syntax::Surface).unwrap_err().0
    };
    assert_eq!(wf_error("fn main() -> Vec<Nat, 2> { [1, 2, 3] }"), "1:28: expected Vec<Nat, 2>, found Vec<Nat, 3>");
    assert_eq!(
        wf_error("fn f(xs: Array) -> Nat { len(xs) + len(xs) }\nfn main() -> Nat { 0 }"),
        "1:30: `xs` has quantity `once` but is used more than once\n  1:30  `xs`\n  1:40  `xs`\n  help: mark it `shared` to share it, as `shared xs: Array` or `let shared xs = …;`"
    );
    let map = "enum List { Nil, Cons(Nat, List) }\nfn map(f: Nat -> Nat, xs: List) -> List { match xs { Nil => Nil, Cons(x, r) => Cons(f(x), map(f, r)) } }\nfn main() -> Nat { 0 }";
    assert!(
        wf_error(map).ends_with("help: mark it `shared` to share it, as `shared f: Nat -> Nat`; callers must then pass a function pointer: a definition, or a closure that uses no local variable"),
        "{}",
        wf_error(map)
    );
    assert_eq!(wf_error("fn main() -> Nat { let g = |x| x + 1; 0 }"), "1:29: the type of `x` is not known here: write `|x: T| e`");
    assert_eq!(wf_error("fn main() -> Bool { sort(true) }"), "1:26: `sort(v)` sorts a vector of Nats, `Vec<Nat, n>`, not Bool");
    // Every length is at least 1, so `n + 2` needs three values; an unsolved length prints as `_`.
    let first = "fn first(v: Vec<Nat, n + 2>) -> Nat { let (x, _) = v; x }\n";
    assert_eq!(
        wf_error(&format!("{first}fn main() -> Nat {{ first([5, 6]) }}")),
        "2:26: this vector has 2 values, but at least 3 are needed here, since every length is at least 1"
    );
    assert_eq!(
        wf_error(&format!("{first}fn main() -> Nat {{ first(5) }}")),
        "2:26: expected Vec<Nat, _ + 2>, found Nat"
    );

    let core_error = |src: &str| {
        let (fresh, core) = desugar::from_src(src).unwrap();
        elaborator::elaborate_sexps(src, &core, &fresh).unwrap_err().0
    };
    assert_eq!(core_error("(def (main) (Vec 2 Nat) (vec 1 2 3))"), "1:25: expected (Vec 2 Nat), found (Vec 3 Nat)");
}

// Compiles every program in both spellings. In a debug build this runs emit's assertion that it
// copies only binders the checker lets a `DUP` copy (`work/quantities.md` §2) over the corpus.
#[test]
fn every_program_compiles() {
    let mut names: Vec<String> = std::fs::read_dir(programs_dir())
        .unwrap()
        .filter_map(|e| e.unwrap().file_name().into_string().ok())
        .filter(|n| n.ends_with(".wf") || n.ends_with(".sexpr"))
        .collect();
    names.sort();
    assert!(names.len() >= 68, "expected both spellings of every program, found {}", names.len());
    for name in &names {
        let src = load(name);
        let (fresh, core) = desugar::from_path_src(name, &src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let module = elaborate_sexps(&src, &core, &fresh).unwrap_or_else(|e| panic!("{name}: {e}"));
        compiler::compile_module(module).unwrap_or_else(|e| panic!("{name}: {e}"));
    }
}
