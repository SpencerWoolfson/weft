//! Nested patterns, compiled to the core's one-level matches (work/surface-syntax.md §10.4,
//! step 5).
//!
//! The core's `match` on a data value takes one arm per constructor, each binding that
//! constructor's fields to names. A surface `match` may nest patterns (`Cons(x, Cons(y, r))`), use
//! `_` for the rest, and take apart pairs. This module turns such a match into nested core
//! matches, by the pattern-matrix method that compilers for ML-family languages use: a matrix with
//! one row per arm and one column per value still to test. Take the first column where the first
//! row has a constructor, and make one core arm per constructor of its enum; each arm continues
//! with the rows that can still match, with that column replaced by the constructor's fields.
//! When the first row has nothing left to test, it is the arm that runs.
//!
//! **Every value is used once on every path**, as quantities require of data. A name bound to a
//! value that has already been taken apart (`xs` in `Nil => 0, xs => f(xs)`, after testing for
//! `Cons`) is bound to the value rebuilt from its fields, since the fields are all that remain.

use std::collections::HashMap;

use sexp::{Error, Sexp, line_col};

/// A surface pattern.
#[derive(Clone, Debug)]
pub enum Pat {
    Wild(usize),
    Name(String, usize),
    Num(String, usize),
    /// A constructor and its fields' patterns; no fields for `Nil`.
    Ctor(String, Vec<Pat>, usize),
    /// A pair. The parser nests longer tuples: `(a, b, c)` is `(a, (b, c))`.
    Pair(Box<Pat>, Box<Pat>, usize),
}

impl Pat {
    pub fn pos(&self) -> usize {
        match self {
            Pat::Wild(p) | Pat::Name(_, p) | Pat::Num(_, p) | Pat::Ctor(_, _, p) | Pat::Pair(_, _, p) => *p,
        }
    }

    // A name or `_`: matches anything, and tests nothing.
    fn is_variable(&self) -> bool {
        matches!(self, Pat::Wild(_) | Pat::Name(..))
    }
}

/// Every enum's constructors, in declaration order, with their number of fields, and every
/// struct's field names. A struct is an enum with one constructor, `Person.mk` (work/struct.md).
#[derive(Default)]
pub struct Enums {
    of_ctor: HashMap<String, String>,
    variants: HashMap<String, Vec<(String, usize)>>,
    structs: HashMap<String, Vec<String>>,
}

impl Enums {
    /// From the core `(data Name (Ctor T …) …)` and `(struct Name (field T) …)` items the parser
    /// made of the program's enums and structs.
    pub fn from_data(items: &[Sexp]) -> Self {
        let mut enums = Enums::default();
        for item in items {
            let Sexp::List(parts, _) = item else { continue };
            let [Sexp::Atom(data, _), header, ctors @ ..] = parts.as_slice() else { continue };
            if data != "data" && data != "struct" {
                continue;
            }
            // `List`, or `(List A)` with type parameters.
            let name = match header {
                Sexp::Atom(name, _) => name,
                Sexp::List(h, _) if let Some(Sexp::Atom(name, _)) = h.first() => name,
                _ => continue,
            };
            if data == "struct" {
                let fields: Vec<String> = ctors
                    .iter()
                    .filter_map(|f| match f {
                        Sexp::List(f, _) if let Some(Sexp::Atom(field, _)) = f.first() => Some(field.clone()),
                        _ => None,
                    })
                    .collect();
                let ctor = struct_ctor(name);
                enums.of_ctor.insert(ctor.clone(), name.clone());
                enums.variants.insert(name.clone(), vec![(ctor, fields.len())]);
                enums.structs.insert(name.clone(), fields);
                continue;
            }
            let mut variants = Vec::new();
            for c in ctors {
                if let Sexp::List(c, _) = c
                    && let Some(Sexp::Atom(ctor, _)) = c.first()
                {
                    enums.of_ctor.insert(ctor.clone(), name.clone());
                    variants.push((ctor.clone(), c.len() - 1));
                }
            }
            enums.variants.insert(name.clone(), variants);
        }
        enums
    }

    /// Whether `name` is an enum.
    pub fn is_type(&self, name: &str) -> bool {
        self.variants.contains_key(name)
    }

    pub fn is_ctor(&self, name: &str) -> bool {
        self.of_ctor.contains_key(name)
    }

    /// The field names of the struct called `name`, if it is one.
    pub fn struct_fields(&self, name: &str) -> Option<&[String]> {
        self.structs.get(name).map(Vec::as_slice)
    }

    /// How many variants the enum of constructor `ctor` has: 1 for a struct, whose `let` can't
    /// fail.
    pub fn variant_count(&self, ctor: &str) -> Option<usize> {
        self.of_ctor.get(ctor).map(|e| self.variants[e].len())
    }

    /// A constructor as an error message names it: a struct's as the struct, `Person`, since a
    /// program never writes `Person.mk`.
    pub fn shown<'n>(&self, ctor: &'n str) -> &'n str {
        match ctor.strip_suffix(".mk") {
            Some(name) if self.structs.contains_key(name) => name,
            _ => ctor,
        }
    }

    fn arity(&self, ctor: &str) -> Option<usize> {
        let e = self.of_ctor.get(ctor)?;
        self.variants[e].iter().find(|(c, _)| c == ctor).map(|(_, k)| *k)
    }
}

/// One arm of a surface `match`.
pub struct Arm {
    pub pat: Pat,
    pub body: Sexp,
    pub pos: usize,
}

/// Whether the core can take these arms as they are: one level of patterns, each constructor at
/// most once, and no catch-all arm beside constructor arms. Every program written before nested
/// patterns existed is flat, and keeps exactly the core it had.
pub fn is_flat(arms: &[Arm]) -> bool {
    let has_ctor = arms.iter().any(|a| matches!(a.pat, Pat::Ctor(..)));
    let mut seen = Vec::new();
    arms.iter().all(|a| match &a.pat {
        Pat::Ctor(c, fields, _) => {
            let first = !seen.contains(&c);
            seen.push(c);
            first && fields.iter().all(Pat::is_variable)
        }
        Pat::Wild(_) | Pat::Name(..) | Pat::Num(..) => !has_ctor,
        Pat::Pair(..) => false,
    })
}

/// A flat arm's pattern in the core: `Nil` as `(Nil)`, `Cons(x, r)` as `(Cons x r)`, a number or
/// a name (for a match on a `Nat` or a length) as an atom.
pub fn flat_pattern(pat: &Pat) -> Sexp {
    match pat {
        Pat::Wild(p) => atom("_", *p),
        Pat::Name(n, p) | Pat::Num(n, p) => atom(n, *p),
        Pat::Ctor(c, fields, p) => {
            let mut items = vec![atom(c, *p)];
            items.extend(fields.iter().map(flat_pattern));
            Sexp::List(items, *p)
        }
        Pat::Pair(..) => unreachable!("a flat match has no pairs"),
    }
}

/// The core name of a struct's constructor: `Person.mk` (work/struct.md §2a).
pub fn struct_ctor(name: &str) -> String {
    format!("{name}.mk")
}

fn atom(text: &str, pos: usize) -> Sexp {
    Sexp::Atom(text.to_string(), pos)
}

/// Compiles a `match` whose arms aren't flat.
pub struct Compiler<'a> {
    pub src: &'a str,
    pub enums: &'a Enums,
    /// Names this module makes are `{stem}p0`, `{stem}p1`, …: the stem appears nowhere in the
    /// source, so they can't capture a name of the program's.
    pub stem: &'a str,
    pub next: &'a mut usize,
}

// One value being tested: its name, and once it has been taken apart on the current path, the
// constructor and the values of its fields (`"pair"` for a pair).
struct Var {
    name: String,
    built: Option<(String, Vec<usize>)>,
}

// One row of the matrix: the patterns still to test, one per column, the names already bound
// (name, value, position), and the arm it came from.
#[derive(Clone)]
struct Row {
    pats: Vec<Pat>,
    binds: Vec<(String, usize)>,
    arm: usize,
}

struct Matrix<'c, 'a> {
    c: &'c mut Compiler<'a>,
    vars: Vec<Var>,
    arms: Vec<Arm>,
    used: Vec<bool>,
    pos: usize,
}

impl Compiler<'_> {
    /// `(match scrutinee …)` for `arms`, through nested core matches.
    pub fn compile(&mut self, scrutinee: Sexp, arms: Vec<Arm>, pos: usize) -> Result<Sexp, Error> {
        // The value under test needs a name. A name already has one; anything else gets a `let`.
        let (root, wrap) = match &scrutinee {
            Sexp::Atom(n, _) if !self.enums.is_ctor(n) && n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') => {
                (n.clone(), None)
            }
            _ => (self.fresh(), Some(scrutinee)),
        };
        let rows = arms
            .iter()
            .enumerate()
            .map(|(i, a)| Row { pats: vec![a.pat.clone()], binds: Vec::new(), arm: i })
            .collect();
        let used = vec![false; arms.len()];
        let mut m = Matrix { c: self, vars: vec![Var { name: root.clone(), built: None }], arms, used, pos };
        let body = m.rows(vec![0], rows)?;
        if let Some(i) = m.used.iter().position(|u| !u) {
            return m.error(m.arms[i].pos, "this arm is never reached: the arms above it match everything it does");
        }
        Ok(match wrap {
            Some(value) => Sexp::List(vec![atom("let", pos), Sexp::List(vec![atom(&root, pos), value], pos), body], pos),
            None => body,
        })
    }

    fn fresh(&mut self) -> String {
        let name = format!("{}p{}", self.stem, *self.next);
        *self.next += 1;
        name
    }
}

impl Matrix<'_, '_> {
    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.c.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    fn new_var(&mut self) -> usize {
        let name = self.c.fresh();
        self.vars.push(Var { name, built: None });
        self.vars.len() - 1
    }

    // The value `v` as an expression: its name, or, once taken apart on this path, rebuilt from
    // its fields.
    fn rebuild(&self, v: usize) -> Sexp {
        let pos = self.pos;
        match &self.vars[v].built {
            None => atom(&self.vars[v].name, pos),
            Some((ctor, fields)) if fields.is_empty() => atom(ctor, pos),
            Some((ctor, fields)) => {
                let mut items = vec![atom(ctor, pos)];
                items.extend(fields.iter().map(|f| self.rebuild(*f)));
                Sexp::List(items, pos)
            }
        }
    }

    // The values not matched by any arm, as a pattern: `Cons(_, Nil)`. The variable 0 is the
    // value under test.
    fn witness(&self, v: usize) -> String {
        match &self.vars[v].built {
            None => "_".to_string(),
            Some((ctor, fields)) if ctor == "pair" => {
                format!("({}, {})", self.witness(fields[0]), self.witness(fields[1]))
            }
            Some((ctor, fields)) if fields.is_empty() => ctor.clone(),
            Some((ctor, fields)) => {
                let parts: Vec<String> = fields.iter().map(|f| self.witness(*f)).collect();
                let name = self.c.enums.shown(ctor);
                match self.c.enums.struct_fields(name) {
                    // A struct's fields by name: `Person { name: _, age: 0 }`.
                    Some(names) if name != ctor => {
                        let parts: Vec<String> = names.iter().zip(&parts).map(|(n, p)| format!("{n}: {p}")).collect();
                        format!("{name} {{ {} }}", parts.join(", "))
                    }
                    _ => format!("{ctor}({})", parts.join(", ")),
                }
            }
        }
    }

    fn rows(&mut self, cols: Vec<usize>, rows: Vec<Row>) -> Result<Sexp, Error> {
        sexp::deep(|| self.rows_node(cols, rows))
    }

    fn rows_node(&mut self, cols: Vec<usize>, rows: Vec<Row>) -> Result<Sexp, Error> {
        let Some(first) = rows.first() else {
            return self.error(self.pos, format!("this `match` has no arm for `{}`", self.witness(0)));
        };
        let Some(j) = first.pats.iter().position(|p| !p.is_variable()) else {
            return Ok(self.run(first, &cols));
        };
        let v = cols[j];
        match &first.pats[j] {
            Pat::Num(_, p) => self.error(*p, "a number pattern can only be a whole arm of a match on a number"),
            Pat::Pair(..) => self.split_pair(cols, rows, j, v),
            Pat::Ctor(c, _, _) => {
                let enum_name = self.c.enums.of_ctor[c].clone();
                self.split_ctor(cols, rows, j, v, &enum_name)
            }
            Pat::Wild(_) | Pat::Name(..) => unreachable!("j is the first pattern that tests something"),
        }
    }

    // The first row matches: bind its names, then its body.
    fn run(&mut self, row: &Row, cols: &[usize]) -> Sexp {
        self.used[row.arm] = true;
        let mut binds = row.binds.clone();
        for (p, v) in row.pats.iter().zip(cols) {
            if let Pat::Name(n, _) = p {
                binds.push((n.clone(), *v));
            }
        }
        let pos = self.pos;
        let mut body = self.arms[row.arm].body.clone();
        for (name, v) in binds.into_iter().rev() {
            let value = self.rebuild(v);
            body = Sexp::List(vec![atom("let", pos), Sexp::List(vec![atom(&name, pos), value], pos), body], pos);
        }
        body
    }

    // Column j holds a pair: `(let ((a b) v) …)`, with a and b as two new columns.
    fn split_pair(&mut self, cols: Vec<usize>, rows: Vec<Row>, j: usize, v: usize) -> Result<Sexp, Error> {
        let (a, b) = (self.new_var(), self.new_var());
        let mut next = Vec::new();
        for row in rows {
            let mut row = row;
            let pat = row.pats.remove(j);
            let parts = match pat {
                Pat::Pair(x, y, _) => [*x, *y],
                Pat::Wild(p) => [Pat::Wild(p), Pat::Wild(p)],
                Pat::Name(n, p) => {
                    row.binds.push((n, v));
                    [Pat::Wild(p), Pat::Wild(p)]
                }
                other => return self.error(other.pos(), "expected a pair pattern `(a, b)` here, as in the arms above"),
            };
            row.pats.splice(j..j, parts);
            next.push(row);
        }
        let mut cols = cols;
        cols.splice(j..j + 1, [a, b]);
        self.vars[v].built = Some(("pair".to_string(), vec![a, b]));
        let inner = self.rows(cols, next);
        self.vars[v].built = None;
        let pos = self.pos;
        let names = Sexp::List(vec![atom(&self.vars[a].name, pos), atom(&self.vars[b].name, pos)], pos);
        Ok(Sexp::List(
            vec![atom("let", pos), Sexp::List(vec![names, atom(&self.vars[v].name, pos)], pos), inner?],
            pos,
        ))
    }

    // Column j holds a value of `enum_name`: one core arm per constructor, in declaration order.
    fn split_ctor(&mut self, cols: Vec<usize>, rows: Vec<Row>, j: usize, v: usize, enum_name: &str) -> Result<Sexp, Error> {
        let pos = self.pos;
        let variants = self.c.enums.variants[enum_name].clone();
        let mut items = vec![atom("match", pos), atom(&self.vars[v].name, pos)];
        for (ctor, k) in variants {
            let fields: Vec<usize> = (0..k).map(|_| self.new_var()).collect();
            let mut next = Vec::new();
            for row in &rows {
                let mut row = row.clone();
                let pat = row.pats.remove(j);
                let parts = match pat {
                    Pat::Ctor(c, ps, p) if c == ctor => {
                        if ps.len() != k {
                            return self.error(p, format!("`{c}` has {k} field{}, but this pattern gives {}", if k == 1 { "" } else { "s" }, ps.len()));
                        }
                        ps
                    }
                    Pat::Ctor(c, _, p) => {
                        if self.c.enums.of_ctor.get(&c).map(String::as_str) != Some(enum_name) {
                            return self.error(p, format!("`{c}` isn't a constructor of `{enum_name}`, which the arms above match on"));
                        }
                        continue; // another constructor of the same enum: this row can't match here
                    }
                    Pat::Wild(p) => vec![Pat::Wild(p); k],
                    Pat::Name(n, p) => {
                        row.binds.push((n, v));
                        vec![Pat::Wild(p); k]
                    }
                    other => return self.error(other.pos(), format!("expected a pattern for a `{enum_name}` here")),
                };
                row.pats.splice(j..j, parts);
                next.push(row);
            }
            let mut arm_cols = cols.clone();
            arm_cols.splice(j..j + 1, fields.iter().copied());
            self.vars[v].built = Some((ctor.clone(), fields.clone()));
            let inner = self.rows(arm_cols, next);
            self.vars[v].built = None;
            let mut pattern = vec![atom(&ctor, pos)];
            pattern.extend(fields.iter().map(|f| atom(&self.vars[*f].name, pos)));
            items.push(Sexp::List(vec![Sexp::List(pattern, pos), inner?], pos));
        }
        Ok(Sexp::List(items, pos))
    }
}

/// Checks that a constructor pattern's name is a constructor with that many fields.
pub fn check_ctor(enums: &Enums, src: &str, name: &str, fields: usize, pos: usize) -> Result<(), Error> {
    let err = |msg: String| {
        let (line, col) = line_col(src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    };
    match enums.arity(name) {
        None => err(format!("`{name}` isn't a constructor")),
        Some(0) if fields > 0 => err(format!("`{name}` has no fields; write it as `{name}`, without `()`")),
        Some(k) if k != fields => {
            err(format!("`{name}` has {k} field{}, but this pattern gives {fields}", if k == 1 { "" } else { "s" }))
        }
        Some(_) => Ok(()),
    }
}
