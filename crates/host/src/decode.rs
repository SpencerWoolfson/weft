//! Builds `main`'s input in the net from a parsed value and the parameter's type: the mirror of
//! `host::show`, which prints a result from the net and the result's type (`work/file-input.md`
//! §2, rec 2).
//!
//! A parser turns a file into a [`Datum`]; this module walks the datum and the type together and
//! writes template nodes, the way the assembler lays out `.ic` text. The type picks the shape:
//! - `Nat`, `W32`, `Bool` and `String` are literals.
//! - A tuple `(A, B, C)` and a `Vec<T, n>` are right-nested pairs, from a list of exactly that many
//!   items. A vector of one is its item.
//! - An enum is read by its shape, so a program can use its own names (`work/file-input.md` §2):
//!   - a **list** has a variant without fields and one whose fields are `(T, itself)`, from a list;
//!   - an **option** has a variant without fields and one with one field that isn't the enum
//!     itself, from `null` or an empty cell (the first) or anything else (the second);
//!   - an enum with **one variant** is a record, its fields in order from a list;
//!   - a **struct** is a record whose fields have names, so a JSON object or a CSV row under a
//!     header fills it by name (`work/struct.md` §3). Extra keys and columns are ignored, and a
//!     missing one is an error unless its field is an option. Without names, it reads as a
//!     record, by position.
//!
//!   Any other enum is an error for now. Constructors are laid out by `compiler::data`, the one
//!   place that knows the layout.
//! - A `Stream` or `Lines` plug is a chain of pairs ended by `*`, from a list.

use std::rc::Rc;

use compiler::data::{self, Shape};
use elaborator::sexp::Error;
use lang::{DataDecl, Syntax, Type};
use runtime::net::{CTOR_BIT, Handle, Port, Tag, Value};

/// A parsed input value, before its type gives it a shape.
#[derive(Clone, Debug, PartialEq)]
pub enum Datum {
    /// A whole number, as JSON writes one. `i128` holds any JSON integer, so an error can quote
    /// one that no Weft type holds.
    Int(i128),
    /// A number with a fractional part or an exponent, as written: no Weft type holds one yet.
    Fraction(String),
    Bool(bool),
    /// A string, as JSON writes one: only a `String` reads it.
    Text(String),
    /// Text whose type decides how to read it, as a CSV cell or a word of a `Stream`: `3` is a
    /// `Nat` or a `String`, `true` a `Bool` or a `String`.
    Cell(String),
    List(Vec<Datum>),
    /// A CSV row, with the line of the file it starts on and the file's header, if it has one:
    /// a list, except that a row of one cell also stands for the cell, so a file with one column
    /// fills a `List<Nat>`. The header names the cells, for a struct to take by name.
    Row(u64, Vec<Datum>, Header),
    /// A JSON object: only a struct reads one, by its field names.
    Object(Vec<(String, Datum)>),
    Null,
}

/// A CSV file's column names, shared by all its rows. `Rc` is a reference-counted pointer: every
/// row holds the same names, and cloning it copies a pointer, not the strings.
pub type Header = Option<Rc<[String]>>;

impl Datum {
    // What the datum is, for an error message.
    fn describe(&self) -> String {
        match self {
            Datum::Int(n) => format!("the number {n}"),
            Datum::Fraction(x) => format!("the fraction {x}"),
            Datum::Bool(b) => format!("`{b}`"),
            Datum::Text(s) => format!("the string {s:?}"),
            Datum::Cell(s) if s.is_empty() => "an empty cell".to_string(),
            Datum::Cell(s) => format!("`{s}`"),
            Datum::List(items) => format!("a list of {}", items.len()),
            Datum::Row(_, cells, _) if cells.len() == 1 => "a row of 1 cell".to_string(),
            Datum::Row(_, cells, _) => format!("a row of {} cells", cells.len()),
            Datum::Object(_) => "a JSON object".to_string(),
            Datum::Null => "null".to_string(),
        }
    }
}

/// Template nodes under construction: what [`value`](Builder::value) has built so far.
pub struct Builder<'a> {
    datas: &'a [DataDecl],
    /// How the program writes types, for error messages: `List<Nat>` in a `.wf` program.
    syntax: Syntax,
    /// The program's string literals: a string `VAL` in a template indexes them.
    literals: &'a mut Vec<String>,
    /// Address of `nodes[0]` in the template.
    base: usize,
    pub nodes: Vec<(Port, Port)>,
}

/// One step into the input, on the way to a datum an error is about.
#[derive(Clone, Debug)]
pub enum Step {
    /// A key of a JSON object: `.age`.
    Key(String),
    /// An item of a JSON array or another list: `[3]`.
    Index(usize),
    /// A CSV row, by the line of the file it starts on.
    Line(u64),
    /// A cell of a CSV row, counted from 1.
    Column(usize),
}

// Where in the input a datum sits: `[3][1]` in JSON, `line 4, column 2` in CSV.
type Path = Vec<Step>;

/// The start of an error about the datum at `path`: `at [3][1]: ` or `line 4, column 2: `, or
/// nothing at the top.
pub fn at(path: &[Step]) -> String {
    let mut out = String::new();
    for step in path {
        match step {
            Step::Index(i) => {
                if out.is_empty() {
                    out.push_str("at ");
                }
                out.push_str(&format!("[{i}]"));
            }
            Step::Key(key) => {
                if out.is_empty() {
                    out.push_str("at $");
                }
                out.push_str(&format!(".{key}"));
            }
            Step::Line(line) => out.push_str(&format!("{}line {line}", if out.is_empty() { "" } else { ", " })),
            Step::Column(c) => out.push_str(&format!("{}column {c}", if out.is_empty() { "" } else { ", " })),
        }
    }
    if out.is_empty() { out } else { out + ": " }
}

fn expected(path: &Path, what: &str, found: &Datum) -> Error {
    Error(format!("{}expected {what}, found {}", at(path), found.describe()))
}

impl<'a> Builder<'a> {
    /// A builder whose first node will sit at template address `base`.
    pub fn new(datas: &'a [DataDecl], syntax: Syntax, literals: &'a mut Vec<String>, base: usize) -> Builder<'a> {
        Builder { datas, syntax, literals, base, nodes: Vec::new() }
    }

    /// `datum` built as a value of type `ty`; the port that points at it.
    pub fn value(&mut self, ty: &Type, datum: &Datum) -> Result<Port, Error> {
        self.at(ty, datum, &mut Vec::new())
    }

    // Recursive once per nested datum, so it grows the stack through `deep`, like every pass. A
    // long list is a loop, not recursion, so only nesting costs stack.
    fn at(&mut self, ty: &Type, datum: &Datum, path: &mut Path) -> Result<Port, Error> {
        elaborator::sexp::deep(|| self.node(ty, datum, path))
    }

    fn node(&mut self, ty: &Type, datum: &Datum, path: &mut Path) -> Result<Port, Error> {
        if let Datum::Row(_, cells, _) = datum
            && let [cell] = cells.as_slice()
            && !self.takes_list(ty)
        {
            path.push(Step::Column(1));
            let port = self.node(ty, cell, path)?;
            path.pop();
            return Ok(port);
        }
        match ty {
            Type::Nat => Ok(Port::val(Value::u32(nat(datum, path)?))),
            Type::W32 => Ok(Port::val(Value::i32(w32(datum, path)? as i32))),
            Type::Bool => match datum {
                Datum::Bool(b) => Ok(Port::val(Value::bool(*b))),
                Datum::Cell(s) if s == "true" || s == "false" => Ok(Port::val(Value::bool(s == "true"))),
                _ => Err(expected(path, "a Bool", datum)),
            },
            Type::String => match datum {
                Datum::Text(s) | Datum::Cell(s) => {
                    self.literals.push(s.clone());
                    Ok(Port::val(Value::string(Handle::from_index(self.literals.len() as u32 - 1))))
                }
                _ => Err(expected(path, "a String", datum)),
            },
            Type::Pair(..) => {
                let mut parts = vec![];
                let mut rest = ty;
                while let Type::Pair(a, b) = rest {
                    parts.push(a.as_ref());
                    rest = b;
                }
                parts.push(rest);
                let items = self.items(datum, Some(parts.len()), "a tuple", path)?;
                let ports = self.each(parts.iter().copied().zip(items), is_row(datum), path)?;
                Ok(self.chain(ports, None))
            }
            Type::Vec(n, elem) => {
                let n = n.as_lit().expect("check allows only vectors of a known length on main");
                let items = self.items(datum, Some(n as usize), "a vector", path)?;
                let ports = self.each(items.iter().map(|d| (elem.as_ref(), d)), is_row(datum), path)?;
                Ok(self.chain(ports, None))
            }
            Type::Stream | Type::Lines => {
                let elem = if *ty == Type::Stream { Type::Nat } else { Type::String };
                let items = self.items(datum, None, "a list", path)?;
                let ports = self.each(items.iter().map(|d| (&elem, d)), is_row(datum), path)?;
                let era = Port::new(Tag::Era, 0, 0);
                Ok(self.chain(ports, Some(era)))
            }
            Type::Adt(name, args) => self.adt(name, args, datum, path),
            Type::Array | Type::Fun(..) | Type::Var(_) | Type::Meta(_) => {
                unreachable!("check allows only data on main: {ty}")
            }
        }
    }

    // Whether a value of `ty` is read from a list, so a one-cell row is a list of one there.
    fn takes_list(&self, ty: &Type) -> bool {
        match ty {
            Type::Pair(..) | Type::Vec(..) | Type::Stream | Type::Lines => true,
            Type::Adt(name, args) => {
                let data = self.datas.iter().find(|d| &d.name == name).expect("check knows every enum");
                let fields = field_types(data, args);
                matches!(shape_of(&fields, ty), Some(EnumShape::List { .. } | EnumShape::Record))
            }
            _ => false,
        }
    }

    // The items of a list datum, `n` of them if `n` is given.
    fn items<'d>(&self, datum: &'d Datum, n: Option<usize>, what: &str, path: &Path) -> Result<&'d [Datum], Error> {
        match (datum, n) {
            (Datum::List(items) | Datum::Row(_, items, _), None) => Ok(items),
            (Datum::List(items) | Datum::Row(_, items, _), Some(n)) if items.len() == n => Ok(items),
            (_, Some(n)) => Err(expected(path, &format!("{what} of {n}"), datum)),
            (_, None) => Err(expected(path, what, datum)),
        }
    }

    // Each datum built at its type, in order, each with its place on the path: a CSV row by its
    // line, a cell of a row (`in_row`) by its column, anything else by its index.
    fn each<'t, 'd>(
        &mut self,
        items: impl Iterator<Item = (&'t Type, &'d Datum)>,
        in_row: bool,
        path: &mut Path,
    ) -> Result<Vec<Port>, Error> {
        let mut ports = Vec::new();
        for (i, (ty, datum)) in items.enumerate() {
            path.push(match datum {
                Datum::Row(line, ..) => Step::Line(*line),
                _ if in_row => Step::Column(i + 1),
                _ => Step::Index(i),
            });
            ports.push(self.at(ty, datum, path)?);
            path.pop();
        }
        Ok(ports)
    }

    // A new node with this label holding `l` and `r`.
    fn push(&mut self, label: u32, l: Port, r: Port) -> Port {
        self.nodes.push((l, r));
        Port::comb(label, 0, (self.base + self.nodes.len() - 1) as u32)
    }

    // Right-nested pairs `(a (b c))`, or `(a (b (c end)))` with an `end`.
    fn chain(&mut self, ports: Vec<Port>, end: Option<Port>) -> Port {
        let mut ports = ports.into_iter().rev();
        let last = match end {
            Some(end) => end,
            None => ports.next().expect("a tuple or vector has at least one item"),
        };
        ports.fold(last, |rest, p| self.push(0, p, rest))
    }

    // A constructor's value from its fields, laid out by `compiler::data`.
    fn construct(&mut self, tag: u32, fields: Vec<Port>) -> Port {
        let era = Port::new(Tag::Era, 0, 0);
        match data::build(tag, fields, |l, r| self.push(0, l, r), || era) {
            Shape::Tag(tag) => Port::val(Value::u32(tag)),
            Shape::Node(tag, l, r) => self.push(CTOR_BIT | tag, l, r),
        }
    }

    fn adt(&mut self, name: &str, args: &[Type], datum: &Datum, path: &mut Path) -> Result<Port, Error> {
        let data = self.datas.iter().find(|d| d.name == name).expect("check knows every enum");
        let fields = field_types(data, args);
        let this = Type::Adt(name.to_string(), args.to_vec());
        let shown = this.show(self.syntax);
        match shape_of(&fields, &this) {
            Some(EnumShape::List { nil, cons }) => {
                let elem = fields[cons as usize][0].clone();
                let items = self.items(datum, None, "a list", path)?;
                let ports = self.each(items.iter().map(|d| (&elem, d)), is_row(datum), path)?;
                let end = self.construct(nil, Vec::new());
                Ok(ports.into_iter().rev().fold(end, |rest, item| self.construct(cons, vec![item, rest])))
            }
            Some(EnumShape::Option { none, some }) => match datum {
                Datum::Null => Ok(self.construct(none, Vec::new())),
                Datum::Cell(s) if s.is_empty() => Ok(self.construct(none, Vec::new())),
                _ => {
                    let field = self.at(&fields[some as usize][0], datum, path)?;
                    Ok(self.construct(some, vec![field]))
                }
            },
            Some(EnumShape::Record) if data.is_struct() => self.by_name(data, &fields[0], &shown.to_string(), datum, path),
            Some(EnumShape::Record) if matches!(datum, Datum::Object(_)) => Err(Error(format!(
                "{}a JSON object fills only a struct, whose fields have names; `{shown}` has its fields by position",
                at(path)
            ))),
            Some(EnumShape::Record) => {
                let items = self.items(datum, Some(fields[0].len()), &format!("a `{shown}`, a list"), path)?;
                let ports = self.each(fields[0].iter().zip(items), is_row(datum), path)?;
                Ok(self.construct(0, ports))
            }
            None => Err(Error(format!(
                "{}`{shown}` can't be read from input yet: only lists, options and enums with one variant can",
                at(path)
            ))),
        }
    }
}

impl Builder<'_> {
    // A struct from a JSON object or a CSV row under a header, each field by its name; from any
    // other datum, by position, as a record.
    fn by_name(&mut self, data: &DataDecl, types: &[Type], shown: &str, datum: &Datum, path: &mut Path) -> Result<Port, Error> {
        let names = &data.ctors[0].field_names;
        let mut ports = Vec::new();
        match datum {
            Datum::Object(pairs) => {
                for (name, ty) in names.iter().zip(types) {
                    match pairs.iter().find(|(k, _)| k == name) {
                        Some((_, value)) => {
                            path.push(Step::Key(name.clone()));
                            ports.push(self.at(ty, value, path)?);
                            path.pop();
                        }
                        None => ports.push(self.missing(ty, shown, name, "key", path)?),
                    }
                }
            }
            Datum::Row(_, cells, Some(header)) => {
                for (name, ty) in names.iter().zip(types) {
                    match header.iter().position(|h| h == name) {
                        Some(j) => {
                            path.push(Step::Column(j + 1));
                            ports.push(self.at(ty, &cells[j], path)?);
                            path.pop();
                        }
                        None => ports.push(self.missing(ty, shown, name, "column", path)?),
                    }
                }
            }
            _ => {
                let items = self.items(datum, Some(types.len()), &format!("a `{shown}`, a list"), path)?;
                ports = self.each(types.iter().zip(items), is_row(datum), path)?;
            }
        }
        Ok(self.construct(0, ports))
    }

    // A field with no key or column of its name: an option's variant without fields, or an error.
    fn missing(&mut self, ty: &Type, shown: &str, name: &str, what: &str, path: &Path) -> Result<Port, Error> {
        if let Type::Adt(n, args) = ty
            && let Some(data) = self.datas.iter().find(|d| &d.name == n)
            && let Some(EnumShape::Option { none, .. }) = shape_of(&field_types(data, args), ty)
        {
            return Ok(self.construct(none, Vec::new()));
        }
        Err(Error(format!("{}no {what} `{name}`, which `{shown}` needs", at(path))))
    }
}

fn is_row(datum: &Datum) -> bool {
    matches!(datum, Datum::Row(..))
}

// Each variant's field types, with the type arguments filled in.
fn field_types(data: &DataDecl, args: &[Type]) -> Vec<Vec<Type>> {
    data.ctors.iter().map(|c| c.fields.iter().map(|f| f.subst(&data.params, args)).collect()).collect()
}

// The shapes of enum that input can fill (module comment).
enum EnumShape {
    List { nil: u32, cons: u32 },
    Option { none: u32, some: u32 },
    Record,
}

// Which shape an enum has, from its variants' field types (type arguments filled in). `this` is
// the enum itself.
fn shape_of(fields: &[Vec<Type>], this: &Type) -> Option<EnumShape> {
    match fields {
        [only] if !only.is_empty() => Some(EnumShape::Record),
        [a, b] => {
            let (empty, full, tags) = match (a.is_empty(), b.is_empty()) {
                (true, false) => (a, b, (0, 1)),
                (false, true) => (b, a, (1, 0)),
                _ => return None,
            };
            debug_assert!(empty.is_empty());
            match full.as_slice() {
                [_, rest] if rest == this => Some(EnumShape::List { nil: tags.0, cons: tags.1 }),
                [field] if field != this => Some(EnumShape::Option { none: tags.0, some: tags.1 }),
                _ => None,
            }
        }
        _ => None,
    }
}

fn nat(datum: &Datum, path: &Path) -> Result<u32, Error> {
    let n = match datum {
        Datum::Int(n) => *n,
        Datum::Cell(s) => match s.parse::<i128>() {
            Ok(n) => n,
            Err(_) if is_number(s) => return Err(Error(format!("{}`{s}` is too large for a Nat", at(path)))),
            Err(_) => return Err(expected(path, "a Nat", datum)),
        },
        Datum::Fraction(x) => return Err(Error(format!("{}{x} is not a Nat; Weft has no fractions yet", at(path)))),
        _ => return Err(expected(path, "a Nat", datum)),
    };
    match u32::try_from(n) {
        Ok(n) => Ok(n),
        Err(_) if n < 0 => Err(Error(format!("{}{n} is negative, so it isn't a Nat; a W32 can hold it", at(path)))),
        Err(_) => Err(Error(format!("{}{n} is too large for a Nat, which holds at most {}", at(path), u32::MAX))),
    }
}

// A `W32` holds 32 bits: any number from -2^31 to 2^32 - 1 fits, a negative one as its two's
// complement (`-3` is `-3w`).
fn w32(datum: &Datum, path: &Path) -> Result<u32, Error> {
    let n = match datum {
        Datum::Int(n) => *n,
        Datum::Cell(s) => match s.parse::<i128>() {
            Ok(n) => n,
            Err(_) if is_number(s) => return Err(Error(format!("{}`{s}` doesn't fit in 32 bits", at(path)))),
            Err(_) => return Err(expected(path, "a W32", datum)),
        },
        Datum::Fraction(x) => return Err(Error(format!("{}{x} is not a W32; Weft has no fractions yet", at(path)))),
        _ => return Err(expected(path, "a W32", datum)),
    };
    if (i128::from(i32::MIN)..=i128::from(u32::MAX)).contains(&n) {
        Ok(n as u32) // keeps the low 32 bits: two's complement for a negative
    } else {
        Err(Error(format!("{}{n} doesn't fit in 32 bits", at(path))))
    }
}

// Whether `s` is an optional sign and digits, so a failed parse means it was too large.
fn is_number(s: &str) -> bool {
    let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

#[cfg(test)]
mod tests {
    use super::Datum::{self, *};
    use super::Header;
    use crate::console::Input;
    use crate::threads;

    fn int(n: i128) -> Datum {
        Int(n)
    }
    fn cell(s: &str) -> Datum {
        Cell(s.to_string())
    }
    fn text(s: &str) -> Datum {
        Text(s.to_string())
    }

    // Runs `src` with `values` on one thread (the reference runtime) and on four, checks they
    // agree, and returns the output.
    fn run(src: &str, values: &[Datum]) -> Result<String, String> {
        let one = threads::run("t.wf", src, Input::Values(values), 1, None).map(|t| t.result).map_err(|e| e.0);
        let four = threads::run("t.wf", src, Input::Values(values), 4, None).map(|t| t.result).map_err(|e| e.0);
        assert_eq!(one, four, "the runtimes disagree on {src}");
        one
    }

    // `main` returns its input unchanged, so `show` prints back what `decode` built.
    fn echo(decls: &str, ty: &str, value: Datum) -> Result<String, String> {
        let src = format!("{decls} fn main(x: {ty}) -> {ty} {{ x }}");
        run(&src, &[value]).map(|out| out.trim_end().to_string())
    }

    const LIST: &str = "enum List<T> { Nil, Cons(T, List<T>) }";
    // The same shape with the variants the other way round, and other names.
    const SEQ: &str = "enum Seq<T> { More(T, Seq<T>), Done }";
    const OPT: &str = "enum Opt<T> { Nothing, Just(T) }";
    const ROW: &str = "enum Row { MkRow(String, Nat, Bool) }";

    #[test]
    fn builds_what_show_prints() {
        let cases = [
            ("", "Nat", int(7), "7"),
            ("", "Nat", cell("4294967295"), "4294967295"),
            ("", "W32", int(-3), "4294967293w"),
            ("", "W32", cell("5"), "5w"),
            ("", "Bool", Bool(true), "true"),
            ("", "Bool", cell("false"), "false"),
            ("", "String", text("hi \"you\""), "\"hi \\\"you\\\"\""),
            ("", "String", cell("42"), "\"42\""),
            ("", "(Nat, Bool, String)", List(vec![int(1), Bool(false), text("x")]), "(1, false, \"x\")"),
            ("", "Vec<Nat, 3>", List(vec![int(1), int(2), int(3)]), "[1, 2, 3]"),
            ("", "Vec<Nat, 1>", List(vec![int(9)]), "[9]"),
            (LIST, "List<Nat>", List(vec![int(1), int(2)]), "Cons(1, Cons(2, Nil))"),
            (LIST, "List<Nat>", List(vec![]), "Nil"),
            (SEQ, "Seq<Bool>", List(vec![Bool(true)]), "More(true, Done)"),
            (OPT, "Opt<Nat>", int(3), "Just(3)"),
            (OPT, "Opt<Nat>", Null, "Nothing"),
            (OPT, "Opt<Nat>", cell(""), "Nothing"),
            (ROW, "Row", List(vec![text("ada"), cell("36"), cell("true")]), "MkRow(\"ada\", 36, true)"),
        ];
        for (decls, ty, value, want) in cases {
            assert_eq!(echo(decls, ty, value.clone()).as_deref(), Ok(want), "{ty} from {value:?}");
        }
        // Nested: a list of records with an optional field.
        let decls = format!("{LIST} {OPT} enum P {{ MkP(String, Opt<Nat>) }}");
        let rows = List(vec![List(vec![text("a"), int(1)]), List(vec![text("b"), Null])]);
        assert_eq!(
            echo(&decls, "List<P>", rows).as_deref(),
            Ok("Cons(MkP(\"a\", Just(1)), Cons(MkP(\"b\", Nothing), Nil))")
        );
    }

    // A program that takes its input apart, not only one that hands it back.
    #[test]
    fn programs_compute_on_their_input() {
        let src = format!(
            "{LIST} enum Row {{ Entry(String, Nat) }}
             fn total(rows: List<Row>) -> Nat {{
                 match rows {{
                     Nil => 0,
                     Cons(r, rest) => match r {{ Entry(_, n) => n + total(rest) }},
                 }}
             }}
             fn main(rows: List<Row>, bonus: Nat) -> Nat {{ total(rows) + bonus }}"
        );
        let rows = List((1..=100).map(|i| List(vec![text("x"), int(i)])).collect());
        assert_eq!(run(&src, &[rows, int(5)]).as_deref(), Ok("5055\n"));
    }

    // work/struct.md §3: a struct takes JSON keys and CSV columns by name.
    #[test]
    fn structs_read_fields_by_name() {
        const P: &str = "enum Opt<T> { Nothing, Just(T) } struct P { name: String, age: Nat, nick: Opt<String> }";
        let obj = |pairs: &[(&str, Datum)]| Object(pairs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect());
        // Keys in any order, extra keys ignored, a missing option is `Nothing`.
        let value = obj(&[("age", int(36)), ("extra", Bool(true)), ("name", text("ada"))]);
        assert_eq!(echo(P, "P", value).as_deref(), Ok("P { name: \"ada\", age: 36, nick: Nothing }"));
        // A CSV row under a header, columns in any order.
        let header: Header = Some(["nick", "age", "name"].iter().map(|s| s.to_string()).collect());
        let row = Row(2, vec![cell("A"), cell("36"), cell("ada")], header);
        assert_eq!(echo(P, "P", row).as_deref(), Ok("P { name: \"ada\", age: 36, nick: Just(\"A\") }"));
        // Without names, by position.
        let row = Row(1, vec![cell("ada"), cell("36"), cell("")], None);
        assert_eq!(echo(P, "P", row).as_deref(), Ok("P { name: \"ada\", age: 36, nick: Nothing }"));
        // Errors name the key or column.
        let err = |value: Datum| echo(P, "P", value).unwrap_err();
        assert_eq!(err(obj(&[("name", text("ada"))])), "the input of `x`: no key `age`, which `P` needs");
        assert_eq!(err(obj(&[("name", int(1)), ("age", int(2))])), "the input of `x`: at $.name: expected a String, found the number 1");
        let header: Header = Some(["name", "years"].iter().map(|s| s.to_string()).collect());
        let rows = List(vec![Row(2, vec![cell("ada"), cell("36")], header)]);
        assert_eq!(echo(&format!("{LIST} {P}"), "List<P>", rows).unwrap_err(), "the input of `x`: line 2: no column `age`, which `P` needs");
        // An object for an enum with fields by position.
        assert_eq!(
            echo(ROW, "Row", obj(&[])).unwrap_err(),
            "the input of `x`: a JSON object fills only a struct, whose fields have names; `Row` has its fields by position"
        );
    }

    #[test]
    fn says_what_is_wrong_and_where() {
        let err = |decls: &str, ty: &str, value: Datum| echo(decls, ty, value).unwrap_err();
        let at = |msg: &str| format!("the input of `x`: {msg}");
        assert_eq!(err("", "Nat", text("3")), at("expected a Nat, found the string \"3\""));
        assert_eq!(err("", "Nat", cell("abc")), at("expected a Nat, found `abc`"));
        assert_eq!(err("", "Nat", int(-3)), at("-3 is negative, so it isn't a Nat; a W32 can hold it"));
        assert_eq!(err("", "Nat", int(1 << 32)), at("4294967296 is too large for a Nat, which holds at most 4294967295"));
        assert_eq!(
            err("", "Nat", cell("99999999999999999999")),
            at("99999999999999999999 is too large for a Nat, which holds at most 4294967295")
        );
        let huge = "9".repeat(50);
        assert_eq!(err("", "Nat", cell(&huge)), at(&format!("`{huge}` is too large for a Nat")));
        assert_eq!(err("", "Nat", Fraction("3.0".into())), at("3.0 is not a Nat; Weft has no fractions yet"));
        assert_eq!(err("", "W32", int(-(1 << 31) - 1)), at("-2147483649 doesn't fit in 32 bits"));
        assert_eq!(err("", "Bool", cell("yes")), at("expected a Bool, found `yes`"));
        assert_eq!(err("", "(Nat, Nat)", List(vec![int(1)])), at("expected a tuple of 2, found a list of 1"));
        assert_eq!(err("", "Vec<Nat, 2>", int(1)), at("expected a vector of 2, found the number 1"));
        assert_eq!(err(LIST, "List<Nat>", List(vec![int(1), cell("no")])), at("at [1]: expected a Nat, found `no`"));
        let rows = List(vec![List(vec![text("a"), int(1), Bool(true)]), List(vec![text("b"), text("2"), Bool(true)])]);
        assert_eq!(err(&format!("{LIST} {ROW}"), "List<Row>", rows), at("at [1][1]: expected a Nat, found the string \"2\""));
        assert_eq!(
            err("enum Shape { Circle(Nat), Rect(Nat, Nat) }", "Shape", int(1)),
            at("`Shape` can't be read from input yet: only lists, options and enums with one variant can")
        );
        // `N` has the option's shape, but its field is `N` itself: a number, not an option.
        assert!(err("enum N { Z, S(N) }", "N", Null).contains("`N` can't be read from input yet"));
    }
}
