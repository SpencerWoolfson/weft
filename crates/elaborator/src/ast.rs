//! Stage 2, the syntax: S-expressions to definitions and expressions (runtime-notes §8, "The first
//! compiler"). IR types live in the `lang` package; this module keeps the parser and re-exports
//! those types as `elaborator::ast::…`.
//!
//! The forms, with `T` for a type and `e` for an expression:
//!
//! ```text
//! (def (f (x T) ...) T e)        a definition: its parameters, its result type and its body
//! (data T (C T ...) ...)         a recursive ADT: constructors, tags 0, 1, … in order
//! x  10  true  false             a variable, a Nat literal and the two Bool literals
//! (e e ...)                      application, curried: (f a b) is ((f a) b)
//! C  (C)                         a constructor without fields, written either way
//! (fn (x T) e)  (fn x e)         λ with one parameter, annotated unless its type is known
//! (let (x e) e)                  let
//! (let ((x y) e) e)              take a pair apart
//!                                (multi-bind let is expanded in `desugar` before this stage)
//! (pair e e)                     a multiplicative pair
//! (+ e e)  (- e e)  (* e e)  (/ e e)  (% e e)  (min e e)  (max e e)   on Nats
//! (& e e)  (| e e)  (^ e e)  (<< e e)  (>> e e)   bitwise on Nats; a shift uses its count mod 32
//! (< e e)  (> e e)  (<= e e)  (>= e e)  (== e e)  (!= e e)   comparisons; == and != on Bools too
//! (and e e)  (or e e)  (not e)   on Bools
//! (array e)  (array e e)         an array of that length; the second Nat fills it, or 0 does
//! (len e) (get e e) (push e e) (pop e) (set e e e)   on an Array, or on a String (Unicode scalars)
//! "text"  (cat e e)              a UTF-8 string, and concatenation
//! (end)  (link e e)              a stream of Nats: empty, or one Nat then a stream
//! (print e)  (print e e)        console output: one Nat, then the rest of the stream
//! (read e)                       console input: the next Nat and the rest of the stream
//! (println e)  (println e e)    one line of text, then the rest of the lines
//! (readln e)                     the next line, and the lines that follow
//! (if e e e)                     on a Bool
//! (match e (0 e) (1 e) (n e))    on a Nat: arms for 0, 1, … in order, then a default that binds n
//! (match e ((C x ...) e) ...)    on an ADT: one arm per constructor, binders for its fields
//! (match n (1 e) … (m e))        on an implicit length, while compiling: arms from 1 (`specialize.rs`)
//! (mark M e)  (mark M (def …))    a marker: M is any S-expression, carried along unread
//! (sort e)                       sort a vector of Nats (deferred; length from types)
//!                                (multi-arg `(sort e e …)` is expanded in `desugar`)
//! (top k e)                      top-k of a vector of Nats (deferred; length from types)
//!                                (multi-arg `(top k e1 …)` is expanded in `desugar`)
//! (vec e ...)                    a vector of one or more values
//! Nat  Bool  Array  Stream  (-> T T)  (Pair T T)  (Vec n T)  T   n is 3, an implicit n, or (+ n 1);
//!                                T may also be a `(data …)` name
//! (def (f (? n Nat) … (x T) ...) T e)   implicit parameters first: lengths the checker infers
//! ```
//!
//! **Recursive ADTs** lower to tagged pairs: `(C a b)` is `(pair #k (pair a b))` with tag k, matched
//! by taking the pair apart and a `SWI` on the tag (runtime-notes §8, "Recursive data (ADTs)").
//! First cut: monomorphic datas (no type parameters, no GADTs yet).
//!
//! **An implicit parameter** `(? n Nat)` is a length that callers leave out: the type checker
//! infers it from the types of the other arguments. Its count is 0: it is erased, so it can appear
//! in types such as `(Vec n Nat)` but not as a value.
//!
//! `_` binds a value that is never used. Names are not resolved here: a variable can name a
//! parameter, a local or a definition, and the type checker tells them apart.
//!
//! **A marker** is an annotation that carries information the program doesn't need, such as which
//! construct of a richer front end an expression came from, so that the expression can be compiled
//! back up to it. Markers are admissible: removing them changes nothing, and `strip_marks` removes
//! them before a program is lowered. The printer keeps them.

use std::fmt;

use crate::sexp::{self, Error, Fresh, Sexp, line_col};

// Re-export the IR so `elaborator::ast::Type` and friends name the same types as `lang`.
pub use lang::{
    AdtArm, ArrayForm, Ctor, DataDecl, Def, Expr, ExprKind, Index, Lengths, Mode, Module, Op, Pattern,
    Term, Type, WordOp, Written, KEYWORDS, OPS, WORD_OPS, is_keyword,
};

// The first item of a list, when it is an atom: the word that says which form the list is.
fn head_word(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::List(items, _) => match items.first() {
            Some(Sexp::Atom(word, _)) => Some(word),
            _ => None,
        },
        Sexp::Atom(..) | Sexp::Str(..) => None,
    }
}

// Reads core S-expressions from `src` into data declarations and definitions.
// Main-language sugar must already have been removed (`desugar` package).
pub fn parse(src: &str) -> Result<Module, Error> {
    let fresh = Fresh::from_src(src);
    let sexps = sexp::read(src)?;
    parse_sexps(src, &sexps, &fresh)
}

/// Parses core S-expressions (after the `desugar` package) into a module.
/// `fresh` should be the same supply desugar used, so generated names stay unique.
pub fn parse_sexps(src: &str, sexps: &[Sexp], fresh: &Fresh) -> Result<Module, Error> {
    let mut datas = Vec::new();
    let mut def_sexps = Vec::new();
    for s in sexps {
        if is_data(s) {
            // Field types may name this or earlier datas; collect names first for the type parser.
            let stub = parse_data_header(src, s)?;
            datas.push(stub);
        } else {
            def_sexps.push(s);
        }
    }
    // Fill field types now that every data name is known.
    // Each data type's name and number of type parameters, for the type parser.
    let data_names: Vec<(String, usize)> = datas.iter().map(|d| (d.name.clone(), d.params.len())).collect();
    for (i, s) in sexps.iter().filter(|s| is_data(s)).enumerate() {
        let params = std::mem::take(&mut datas[i].params);
        datas[i] = parse_data(src, fresh, &data_names, params, s)?;
    }
    check_data_names(src, &datas)?;
    let parser = Parser { src, fresh, data_names: &data_names, type_params: &[] };
    let defs = def_sexps.iter().map(|s| parser.def(s)).collect::<Result<Vec<_>, _>>()?;
    for d in &defs {
        if data_names.iter().any(|(n, _)| n == &d.name) {
            let (line, col) = line_col(src, d.pos);
            return Err(Error(format!("{line}:{col}: `{}` is already a data type", d.name)));
        }
        for data in &datas {
            if data.ctors.iter().any(|c| c.name == d.name) {
                let (line, col) = line_col(src, d.pos);
                return Err(Error(format!("{line}:{col}: `{}` is already a constructor", d.name)));
            }
        }
    }
    Ok(Module { datas, defs })
}

// A data type: `(data …)`, or `(struct …)`, a data type with one constructor whose fields have
// names (work/struct.md §2c).
fn is_data(s: &Sexp) -> bool {
    matches!(head_word(s), Some("data" | "struct"))
}

fn parse_data_header(src: &str, s: &Sexp) -> Result<DataDecl, Error> {
    let Sexp::List(items, pos) = s else { unreachable!("data is a list") };
    if items.len() < 2 {
        let (line, col) = line_col(src, *pos);
        let form = if head_word(s) == Some("struct") { "(struct Name (field T) …)" } else { "(data Name (Ctor …) …)" };
        return Err(Error(format!("{line}:{col}: expected `{form}`")));
    }
    // `Name`, or `(Name A …)` with type parameters.
    let (head, params): (&Sexp, &[Sexp]) = match &items[1] {
        Sexp::List(parts, _) if !parts.is_empty() => (&parts[0], &parts[1..]),
        other => (other, &[]),
    };
    let word = |s: &Sexp, what: &str| match s {
        Sexp::Atom(word, p) => {
            if is_keyword(word) || word.starts_with(|c: char| c.is_ascii_digit()) {
                let (line, col) = line_col(src, *p);
                return Err(Error(format!("{line}:{col}: `{word}` is not a {what}")));
            }
            Ok(word.clone())
        }
        other => {
            let (line, col) = line_col(src, other.pos());
            Err(Error(format!("{line}:{col}: expected the data type's name")))
        }
    };
    let name = word(head, "data type name")?;
    let params = params.iter().map(|p| word(p, "type parameter name")).collect::<Result<_, _>>()?;
    Ok(DataDecl { name, params, ctors: Vec::new(), pos: *pos })
}

fn parse_data(src: &str, fresh: &Fresh, data_names: &[(String, usize)], params: Vec<String>, s: &Sexp) -> Result<DataDecl, Error> {
    // The fields may name the type parameters.
    let parser = Parser { src, fresh, data_names, type_params: &params };
    let Sexp::List(items, pos) = s else { unreachable!("data is a list") };
    let name = match &items[1] {
        Sexp::List(parts, _) => parser.name(&parts[0])?,
        other => parser.name(other)?,
    };
    if head_word(s) == Some("struct") {
        return Ok(DataDecl { ctors: vec![parser.struct_ctor(&name, &items[2..], *pos)?], name, params, pos: *pos });
    }
    if items.len() < 3 {
        return parser.error(*pos, "a data type needs at least one constructor");
    }
    let mut ctors = Vec::new();
    for c in &items[2..] {
        let Sexp::List(parts, cpos) = c else {
            return parser.error(c.pos(), "expected `(Ctor T …)`");
        };
        let Some((cname, fields)) = parts.split_first() else {
            return parser.error(*cpos, "expected `(Ctor T …)`");
        };
        ctors.push(Ctor {
            name: parser.name(cname)?,
            fields: fields.iter().map(|t| parser.ty(t)).collect::<Result<_, _>>()?,
            field_names: Vec::new(),
        });
    }
    Ok(DataDecl { name, params, ctors, pos: *pos })
}

fn check_data_names(src: &str, datas: &[DataDecl]) -> Result<(), Error> {
    let mut type_names = std::collections::HashSet::new();
    let mut ctor_names = std::collections::HashSet::new();
    for data in datas {
        if !type_names.insert(data.name.as_str()) {
            let (line, col) = line_col(src, data.pos);
            return Err(Error(format!("{line}:{col}: `{}` is defined twice", data.name)));
        }
        if data.ctors.is_empty() {
            let (line, col) = line_col(src, data.pos);
            return Err(Error(format!("{line}:{col}: a data type needs at least one constructor")));
        }
        for ctor in &data.ctors {
            if type_names.contains(ctor.name.as_str()) {
                let (line, col) = line_col(src, data.pos);
                return Err(Error(format!("{line}:{col}: `{}` is already a data type", ctor.name)));
            }
            if !ctor_names.insert(ctor.name.as_str()) {
                let (line, col) = line_col(src, data.pos);
                return Err(Error(format!("{line}:{col}: constructor `{}` is defined twice", ctor.name)));
            }
        }
    }
    Ok(())
}

// Parses an expression that a macro generated after type checking, such as the network for
// `(sort v)`. Generated code always parses. It has no source text, so it keeps the positions of the
// form it replaces, and the names it binds start with fresh. Kept for deferred-macro call sites.
#[allow(dead_code)]
pub(crate) fn parse_generated(s: &Sexp, fresh: &Fresh) -> Expr {
    let parser = Parser { src: "", fresh, data_names: &[], type_params: &[] };
    parser.expr(s).expect("generated code parses")
}

struct Parser<'a> {
    src: &'a str, // kept to turn offsets into lines and columns
    fresh: &'a Fresh,
    data_names: &'a [(String, usize)], // each data type and its number of type parameters
    type_params: &'a [String],         // the type parameters in scope
}

impl Parser<'_> {
    fn error<T>(&self, pos: usize, msg: impl fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    fn fresh_prefix(&self) -> String {
        self.fresh.prefix()
    }

    // The items of a list of exactly n items, or an error showing the expected form.
    fn form<'s>(&self, s: &'s Sexp, n: usize, usage: &str) -> Result<&'s [Sexp], Error> {
        match s {
            Sexp::List(items, _) if items.len() == n => Ok(items),
            _ => self.error(s.pos(), format!("expected `{usage}`")),
        }
    }

    // (def (f (x T) ...) T e), or (mark M d) for a definition d
    fn def(&self, s: &Sexp) -> Result<Def, Error> {
        const USAGE: &str = "(def (f (x T) ...) T e)";
        if head_word(s) == Some("mark") {
            let items = self.form(s, 3, "(mark M (def …))")?;
            let mut def = self.def(&items[2])?;
            def.marks.insert(0, items[1].clone());
            return Ok(def);
        }
        if head_word(s) != Some("def") {
            return self.error(s.pos(), format!("expected a definition, `{USAGE}`"));
        }
        let items = self.form(s, 4, USAGE)?;
        let Sexp::List(head, _) = &items[1] else { return self.error(items[1].pos(), "expected `(f (x T) ...)`") };
        let Some((name, params)) = head.split_first() else {
            return self.error(items[1].pos(), "expected the definition's name");
        };
        // Implicit parameters come first: lengths `(? n Nat)` and types `(? A Type)`.
        let first_explicit = params.iter().take_while(|p| head_word(p) == Some("?")).count();
        let mut implicits = Vec::new();
        let mut type_params = Vec::new();
        for p in &params[..first_explicit] {
            match self.implicit(p)? {
                (n, false) => implicits.push(n),
                (a, true) => type_params.push(a),
            }
        }
        if let Some(late) = params[first_explicit..].iter().find(|p| head_word(p) == Some("?")) {
            return self.error(late.pos(), "implicit parameters come before the others");
        }
        // The rest of the definition may name its type parameters.
        let inner = Parser { src: self.src, fresh: self.fresh, data_names: self.data_names, type_params: &type_params };
        let mut explicit = Vec::new();
        let mut param_quantities = Vec::new();
        for p in &params[first_explicit..] {
            let (q, x, t) = inner.param(p)?;
            if let Some(q) = q {
                param_quantities.push((x.clone(), q));
            }
            explicit.push((x, t));
        }
        let result = inner.ty(&items[2])?;
        let body = inner.expr(&items[3])?;
        Ok(Def {
            name: self.name(name)?,
            implicits,
            type_params,
            params: explicit,
            param_quantities,
            shared: Vec::new(),
            result,
            body,
            marks: Vec::new(),
            pos: s.pos(),
        })
    }

    // (? n Nat), a length, or (? A Type), a type parameter: the name, and whether it is a type.
    fn implicit(&self, s: &Sexp) -> Result<(String, bool), Error> {
        let items = self.form(s, 3, "(? n Nat)` or `(? A Type)")?;
        let name = self.name(&items[1])?;
        if matches!(&items[2], Sexp::Atom(t, _) if t == "Type") {
            return Ok((name, true));
        }
        if self.ty(&items[2])? != Type::Nat {
            return self.error(items[2].pos(), "an implicit parameter is a length, `(? n Nat)`, or a type, `(? A Type)`");
        }
        Ok((name, false))
    }

    // (x T), or (q x T) with a quantity (`work/quantities.md` §5).
    fn param(&self, s: &Sexp) -> Result<(Written, String, Type), Error> {
        match s {
            Sexp::List(items, _) if items.len() == 3 => {
                Ok((Some(self.quantity(&items[0])?), self.binder(&items[1])?, self.ty(&items[2])?))
            }
            _ => {
                let items = self.form(s, 2, "(x T)` or `(q x T)")?;
                Ok((None, self.binder(&items[0])?, self.ty(&items[1])?))
            }
        }
    }

    // A quantity in a binder, kept as written. Any single word is accepted here; whether it names a
    // quantity is up to the semiring the checker uses (`Quantity::parse`), so the parser doesn't
    // depend on it.
    fn quantity(&self, s: &Sexp) -> Result<String, Error> {
        match s {
            Sexp::Atom(word, _) => Ok(word.clone()),
            _ => self.error(s.pos(), "expected a quantity, such as 1 or ω, before the name"),
        }
    }

    // Nat | Bool | Array | String | Stream | Lines | (-> T T) | (Pair T T) | (Vec n T) | data name
    fn ty(&self, s: &Sexp) -> Result<Type, Error> {
        const EXPECTED: &str =
            "expected a type: Nat, W32, Bool, Array, String, Stream, Lines, (-> T T), (Pair T T), (Vec n T) or a data type";
        match s {
            Sexp::List(..) if head_word(s) == Some("Vec") => {
                let items = self.form(s, 3, "(Vec n T)")?;
                Ok(Type::Vec(self.index(&items[1])?, Box::new(self.ty(&items[2])?)))
            }
            Sexp::Atom(word, _) if word == "Nat" => Ok(Type::Nat),
            Sexp::Atom(word, _) if word == "W32" => Ok(Type::W32),
            Sexp::Atom(word, _) if word == "Bool" => Ok(Type::Bool),
            Sexp::Atom(word, _) if word == "Array" => Ok(Type::Array),
            Sexp::Atom(word, _) if word == "String" => Ok(Type::String),
            Sexp::Atom(word, _) if word == "Stream" => Ok(Type::Stream),
            Sexp::Atom(word, _) if word == "Lines" => Ok(Type::Lines),
            Sexp::Atom(word, _) if self.type_params.iter().any(|a| a == word) => Ok(Type::Var(word.clone())),
            Sexp::Atom(word, pos) if let Some((_, k)) = self.data_names.iter().find(|(n, _)| n == word) => {
                if *k > 0 {
                    return self.error(*pos, format!("`{word}` takes {k} type argument{}: write `({word} T{})`", if *k == 1 { "" } else { "s" }, " T".repeat(k - 1)));
                }
                Ok(Type::Adt(word.to_string(), Vec::new()))
            }
            // `(List Nat)`: a data type applied to its type arguments.
            Sexp::List(items, pos)
                if let Some(Sexp::Atom(word, _)) = items.first()
                    && let Some((_, k)) = self.data_names.iter().find(|(n, _)| n == word) =>
            {
                if items.len() - 1 != *k {
                    return self.error(*pos, format!("`{word}` takes {k} type argument{}, not {}", if *k == 1 { "" } else { "s" }, items.len() - 1));
                }
                let args = items[1..].iter().map(|t| self.ty(t)).collect::<Result<_, _>>()?;
                Ok(Type::Adt(word.clone(), args))
            }
            Sexp::List(items, _) if items.len() == 3 => {
                let (a, b) = (Box::new(self.ty(&items[1])?), Box::new(self.ty(&items[2])?));
                match &items[0] {
                    Sexp::Atom(word, _) if word == "->" => Ok(Type::Fun(a, b)),
                    Sexp::Atom(word, _) if word == "Pair" => Ok(Type::Pair(a, b)),
                    _ => self.error(s.pos(), EXPECTED),
                }
            }
            _ => self.error(s.pos(), EXPECTED),
        }
    }

    // The length in `(Vec n T)`: a literal, the name of an implicit parameter, or a sum of lengths,
    // `(+ n 1)`. It must be at least 1. Whether names are in scope is the type checker's business.
    fn index(&self, s: &Sexp) -> Result<Index, Error> {
        let n = self.sum(s)?;
        if n.least() == 0 {
            return self.error(s.pos(), "a vector has at least one value");
        }
        Ok(n)
    }

    fn sum(&self, s: &Sexp) -> Result<Index, Error> {
        match s {
            Sexp::Atom(word, pos) if word.starts_with(|c: char| c.is_ascii_digit()) => match word.parse::<u32>() {
                Ok(n) => Ok(Index::lit(n)),
                Err(_) => self.error(*pos, format!("`{word}` is not a length below 2^32")),
            },
            Sexp::List(items, _) if head_word(s) == Some("+") && items.len() >= 3 => {
                items[1..].iter().try_fold(Index::lit(0), |sum, item| Ok(sum.plus(&self.sum(item)?)))
            }
            _ => Ok(Index::term(Term::Var(self.name(s)?))),
        }
    }

    // A name that can be used as a variable: a letter or `_`, then letters, digits, `_` and `-`,
    // and not a keyword. Definition names become `.ic` names, which allow the same characters
    // (`proposals/done/sugar-layer.md` Phase 5: hyphenated names).
    fn name(&self, s: &Sexp) -> Result<String, Error> {
        let Sexp::Atom(word, pos) = s else { return self.error(s.pos(), "expected a name") };
        // A struct's constructor, `Person.mk` (work/struct.md §2a): a name, then `.mk`.
        let base = word.strip_suffix(".mk").unwrap_or(word);
        let mut chars = base.chars();
        let valid = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-');
        if !valid {
            return self.error(*pos, format!("`{word}` is not a name"));
        }
        if is_keyword(word) {
            return self.error(*pos, format!("`{word}` is a keyword, not a name"));
        }
        Ok(word.clone())
    }

    // A struct's fields, `(name String) (age Nat)`, as its one constructor, `Person.mk`.
    fn struct_ctor(&self, name: &str, fields: &[Sexp], pos: usize) -> Result<Ctor, Error> {
        if fields.is_empty() {
            return self.error(pos, "a struct needs at least one field");
        }
        let mut field_names: Vec<String> = Vec::new();
        let mut types = Vec::new();
        for f in fields {
            let Sexp::List(parts, fpos) = f else {
                return self.error(f.pos(), "expected a field, `(name T)`");
            };
            let [field, ty] = parts.as_slice() else {
                return self.error(*fpos, "expected a field, `(name T)`");
            };
            let field = self.name(field)?;
            if field_names.contains(&field) {
                return self.error(*fpos, format!("field `{field}` is defined twice"));
            }
            field_names.push(field);
            types.push(self.ty(ty)?);
        }
        Ok(Ctor { name: Ctor::struct_ctor(name), fields: types, field_names })
    }

    // A name that a form binds. `_` is allowed here, and only here.
    fn binder(&self, s: &Sexp) -> Result<String, Error> {
        match s {
            Sexp::Atom(word, _) if word == "_" => Ok(word.clone()),
            _ => self.name(s),
        }
    }

    // x | (x y)
    fn pattern(&self, s: &Sexp) -> Result<Pattern, Error> {
        match s {
            Sexp::Atom(..) => Ok(Pattern::Name(self.binder(s)?)),
            Sexp::List(items, _) if items.len() == 2 => Ok(Pattern::Pair(self.binder(&items[0])?, self.binder(&items[1])?)),
            _ => self.error(s.pos(), "expected a name or `(x y)`"),
        }
    }

    fn expr(&self, s: &Sexp) -> Result<Expr, Error> {
        sexp::deep(|| self.expr_node(s))
    }

    fn expr_node(&self, s: &Sexp) -> Result<Expr, Error> {
        let kind =         match s {
            Sexp::Str(text, pos) => return Ok(Expr { kind: ExprKind::Str(text.clone()), pos: *pos }),
            Sexp::Atom(word, pos) => self.atom(word, *pos)?,
            Sexp::List(items, pos) => match items.first() {
                None => return self.error(*pos, "`()` is not an expression"),
                Some(Sexp::Atom(word, _)) if is_keyword(word) => self.keyword_form(word, s)?,
                Some(_) => self.application(items, *pos)?,
            },
        };
        Ok(Expr { kind, pos: s.pos() })
    }

    // A W32 literal: digits, maybe a leading `-`, then `w`. Any value from -2^31 to 2^32 - 1 is
    // allowed, since W32 has no sign: `-1w` and `4294967295w` are the same bits.
    fn w32_literal(&self, word: &str, pos: usize) -> Result<ExprKind, Error> {
        match word[..word.len() - 1].parse::<i64>() {
            Ok(n) if (i32::MIN as i64..=u32::MAX as i64).contains(&n) => Ok(ExprKind::W32(n as u32)),
            _ => self.error(pos, format!("`{word}` is not a W32: it needs -2^31 to 2^32 - 1, then `w`")),
        }
    }

    // A literal or a variable.
    fn atom(&self, word: &str, pos: usize) -> Result<ExprKind, Error> {
        match word {
            "true" => Ok(ExprKind::Bool(true)),
            "false" => Ok(ExprKind::Bool(false)),
            "_" => self.error(pos, "`_` can't be used as a value"),
            _ if word.ends_with('w') && word.trim_start_matches('-').starts_with(|c: char| c.is_ascii_digit()) => {
                self.w32_literal(word, pos)
            }
            _ if word.starts_with('-') && word[1..].starts_with(|c: char| c.is_ascii_digit()) => {
                self.error(pos, format!("a Nat has no sign: write `{word}w` for a W32"))
            }
            _ if word.starts_with(|c: char| c.is_ascii_digit()) => match word.parse::<u32>() {
                Ok(n) => Ok(ExprKind::Nat(n)),
                Err(_) => self.error(pos, format!("`{word}` is not a Nat below 2^32")),
            },
            _ => Ok(ExprKind::var(self.name(&Sexp::Atom(word.to_string(), pos))?)),
        }
    }

    // Core conversions: `(w32 n)` is `.CV` with a W32 literal second, and `(natu w)` with a Nat
    // one. Comparison sugar (`>`, `not`, …) lives in `desugar`.
    fn derived_op(&self, word: &str, s: &Sexp) -> Result<Option<ExprKind>, Error> {
        let pos = s.pos();
        if word == "w32" || word == "natu" {
            let items = self.form(s, 2, &format!("({word} e)"))?;
            let a = Box::new(self.expr(&items[1])?);
            let (op, target) = if word == "w32" { (Op::ToW32, ExprKind::W32(0)) } else { (Op::NatU, ExprKind::Nat(0)) };
            return Ok(Some(ExprKind::Op(op, a, Box::new(Expr { kind: target, pos }))));
        }
        Ok(None)
    }

    // (f a b ...), applied one argument at a time. `(f)` is a nullary call (gap-closing C1):
    // same meaning as bare `f` for a zero-parameter definition.
    fn application(&self, items: &[Sexp], pos: usize) -> Result<ExprKind, Error> {
        if items.is_empty() {
            return self.error(pos, "`()` is not an expression");
        }
        if items.len() == 1 {
            return Ok(self.expr(&items[0])?.kind);
        }
        let mut f = self.expr(&items[0])?;
        for arg in &items[1..] {
            let kind = ExprKind::App(Box::new(f), Box::new(self.expr(arg)?));
            f = Expr { kind, pos };
        }
        Ok(f.kind)
    }

    // A list that starts with a keyword: a special form, or an operation.
    fn keyword_form(&self, word: &str, s: &Sexp) -> Result<ExprKind, Error> {
        let boxed = |s: &Sexp| self.expr(s).map(Box::new);
        if let Some(&(_, op)) = OPS.iter().find(|(sym, _)| *sym == word) {
            let items = self.form(s, 3, &format!("({word} e e)"))?;
            return Ok(ExprKind::Op(op, boxed(&items[1])?, boxed(&items[2])?));
        }
        if let Some(&(_, op, mode)) = WORD_OPS.iter().find(|(sym, ..)| *sym == word) {
            let items = self.form(s, 3, &format!("({word} e e)"))?;
            return Ok(ExprKind::Op(Op::Word(op, mode), boxed(&items[1])?, boxed(&items[2])?));
        }
        if let Some(kind) = self.derived_op(word, s)? {
            return Ok(kind);
        }
        if word == "array" {
            let Sexp::List(items, _) = s else { unreachable!("keyword forms are lists") };
            if items.len() != 2 && items.len() != 3 {
                return self.error(s.pos(), "expected `(array e)` or `(array e e)`");
            }
            let args = items[1..].iter().map(|s| self.expr(s)).collect::<Result<Vec<_>, _>>()?;
            return Ok(ExprKind::Array(ArrayForm::New, args));
        }
        if let Some(form) = array_form(word) {
            let usage = format!("({word}{})", " e".repeat(form.arity()));
            let items = self.form(s, form.arity() + 1, &usage)?;
            let args = items[1..].iter().map(|s| self.expr(s)).collect::<Result<Vec<_>, _>>()?;
            return Ok(ExprKind::Array(form, args));
        }
        match word {
            "fn" => {
                // (fn (x T) e), or (fn x e) where the checker can find x's type from around it.
                let items = self.form(s, 3, "(fn (x T) e)`, `(fn (q x T) e)` or `(fn x e)")?;
                let (q, x, t) = match &items[1] {
                    Sexp::Atom(..) => (None, self.binder(&items[1])?, None),
                    _ => {
                        let (q, x, t) = self.param(&items[1])?;
                        (q, x, Some(t))
                    }
                };
                Ok(ExprKind::Fn(q, x, t, boxed(&items[2])?))
            }
            "let" => self.let_form(s),
            "end" => {
                self.form(s, 1, "(end)")?;
                Ok(ExprKind::End)
            }
            "link" => {
                let items = self.form(s, 3, "(link e e)")?;
                Ok(ExprKind::Link(boxed(&items[1])?, boxed(&items[2])?))
            }
            "cat" => {
                let items = self.form(s, 3, "(cat e e)")?;
                Ok(ExprKind::Cat(boxed(&items[1])?, boxed(&items[2])?))
            }
            "print" => self.print_form(s),
            "read" => {
                let items = self.form(s, 2, "(read e)")?;
                Ok(ExprKind::Read(boxed(&items[1])?))
            }
            "println" => self.println_form(s),
            "readln" => {
                let items = self.form(s, 2, "(readln e)")?;
                Ok(ExprKind::ReadLn(boxed(&items[1])?))
            }
            "pair" => {
                let items = self.form(s, 3, "(pair e e)")?;
                Ok(ExprKind::Pair(boxed(&items[1])?, boxed(&items[2])?))
            }
            "if" => {
                let items = self.form(s, 4, "(if e e e)")?;
                Ok(ExprKind::If(boxed(&items[1])?, boxed(&items[2])?, boxed(&items[3])?))
            }
            "match" => self.match_form(s),
            "vec" => {
                let Sexp::List(items, _) = s else { unreachable!("keyword forms are lists") };
                if items.len() < 2 {
                    return self.error(s.pos(), "expected `(vec e ...)`, with at least one value");
                }
                Ok(ExprKind::Vec(items[1..].iter().map(|s| self.expr(s)).collect::<Result<_, _>>()?))
            }
            // (sort v) sorts a vector, whose length the checker finds. Multi-arg `(sort e e …)` is
            // expanded in `desugar` before this stage.
            "sort" => {
                let items = self.form(s, 2, "(sort v)")?;
                Ok(ExprKind::SortVec(boxed(&items[1])?, None, self.fresh_prefix()))
            }
            // (top k v): k is a literal; length of v from types. Multi-arg `(top k e1 …)` is
            // expanded in `desugar`.
            "top" => {
                let items = self.form(s, 3, "(top k v)")?;
                let k = match &items[1] {
                    Sexp::Atom(text, _) => match text.parse::<u32>() {
                        Ok(k) if k >= 1 => k,
                        _ => return self.error(s.pos(), "expected a literal k ≥ 1 in `(top k v)`"),
                    },
                    _ => return self.error(s.pos(), "expected a literal k ≥ 1 in `(top k v)`"),
                };
                Ok(ExprKind::TopVec(
                    k,
                    boxed(&items[2])?,
                    None,
                    self.fresh_prefix(),
                ))
            }
            "mark" => {
                let items = self.form(s, 3, "(mark M e)")?;
                Ok(ExprKind::Mark(items[1].clone(), boxed(&items[2])?))
            }
            "def" => self.error(s.pos(), "a definition can only appear at the top level"),
            _ => self.error(s.pos(), format!("`{word}` can't start an expression")),
        }
    }

    // (match e (0 e) (1 e) … (n e)): the literal arms must be 0, 1, 2, … in order, so that each
    // becomes a branch of a table, and the last arm is the default, which binds the value.
    fn match_form(&self, s: &Sexp) -> Result<ExprKind, Error> {
        const USAGE: &str = "(match e (0 e) … (n e)) or (match e ((C x …) e) …)";
        let Sexp::List(items, _) = s else { unreachable!("keyword forms are lists") };
        if items.len() < 3 {
            return self.error(s.pos(), format!("expected `{USAGE}`, with at least one arm"));
        }
        // ADT match: every arm is `((Ctor x …) e)`.
        if items[2..].iter().all(|arm| {
            matches!(arm, Sexp::List(pair, _) if pair.len() == 2 && matches!(pair[0], Sexp::List(..)))
        }) {
            return self.match_adt_form(items);
        }
        let (default, literal) = items[2..].split_last().unwrap();
        // Arms that start at 1 match a length: there is no length 0.
        let first = match literal.first() {
            Some(Sexp::List(arm, _)) if matches!(arm.first(), Some(Sexp::Atom(word, _)) if word == "1") => 1,
            _ => 0,
        };
        let mut arms = Vec::new();
        for (i, arm) in (first..).zip(literal) {
            let pair = self.form(arm, 2, "(k e)")?;
            match &pair[0] {
                Sexp::Atom(word, _) if word.parse::<usize>() == Ok(i) => arms.push(self.expr(&pair[1])?),
                Sexp::Atom(word, pos) if word.parse::<usize>().is_ok() => {
                    return self.error(*pos, format!("expected the arm for {i}: arms go {first}, {}, {}, … in order", first + 1, first + 2));
                }
                other => return self.error(other.pos(), "only the last arm can bind a name"),
            }
        }
        let pair = self.form(default, 2, "(n e)")?;
        if matches!(&pair[0], Sexp::Atom(word, _) if word.starts_with(|c: char| c.is_ascii_digit())) {
            return self.error(pair[0].pos(), "the last arm must bind a name, such as `(n e)` or `(_ e)`");
        }
        let body = Box::new(self.expr(&pair[1])?);
        if first == 0 {
            return Ok(ExprKind::Match(Box::new(self.expr(&items[1])?), arms, self.binder(&pair[0])?, body));
        }
        // A match on a length: the scrutinee is the length's name. The last arm's binder names a
        // length too, so `_` gets a fresh name, which the checker and specialization can both use.
        let Sexp::Atom(..) = &items[1] else {
            return self.error(items[1].pos(), "a match whose arms start at 1 is on a length, so it names an implicit parameter");
        };
        let m = match self.binder(&pair[0])?.as_str() {
            "_" => format!("{}m", self.fresh_prefix()),
            m => m.to_string(),
        };
        Ok(ExprKind::MatchLength(self.name(&items[1])?, arms, m, body))
    }

    // (let (x e) body) or (let ((x y) e) body). Multi-bind lets are expanded in `desugar`.
    fn let_form(&self, s: &Sexp) -> Result<ExprKind, Error> {
        const USAGE: &str = "(let (x e) e) or (let ((x y) e) e)";
        let items = self.form(s, 3, USAGE)?;
        let body = self.expr(&items[2])?;
        // A bindings list `((x e1) (y e2) …)` is sugar; core has one binding only.
        if let Sexp::List(bindings, _) = &items[1]
            && bindings.len() >= 2
            && bindings.iter().all(|b| matches!(b, Sexp::List(pair, _) if pair.len() == 2))
            && !matches!(&bindings[0], Sexp::List(pair, _) if pair.len() == 2
                && matches!(&pair[0], Sexp::Atom(w, _) if w == "_" || !w.starts_with(|c: char| c.is_ascii_digit()))
                && matches!(&pair[1], Sexp::Atom(w, _) if w == "_" || !w.starts_with(|c: char| c.is_ascii_digit())))
        {
            return self.error(items[1].pos(), "multi-bind `let` must be desugared first");
        }
        // (x e), or (q x e) with a quantity.
        let (q, binding) = match &items[1] {
            Sexp::List(b, _) if b.len() == 3 => (Some(self.quantity(&b[0])?), &b[1..]),
            _ => (None, self.form(&items[1], 2, "(x e)` or `(q x e)")?),
        };
        Ok(ExprKind::Let(
            q,
            self.pattern(&binding[0])?,
            Box::new(self.expr(&binding[1])?),
            Box::new(body),
        ))
    }

    // (match e ((Ctor x …) e) …)
    fn match_adt_form(&self, items: &[Sexp]) -> Result<ExprKind, Error> {
        let mut arms = Vec::new();
        for arm in &items[2..] {
            let pair = self.form(arm, 2, "((Ctor x …) e)")?;
            let Sexp::List(pat, ppos) = &pair[0] else {
                return self.error(pair[0].pos(), "expected `(Ctor x …)`");
            };
            let Some((ctor, binders)) = pat.split_first() else {
                return self.error(*ppos, "expected `(Ctor x …)`");
            };
            arms.push(AdtArm {
                ctor: self.name(ctor)?,
                binders: binders.iter().map(|b| self.binder(b)).collect::<Result<_, _>>()?,
                body: self.expr(&pair[1])?,
                pos: arm.pos(),
            });
        }
        Ok(ExprKind::MatchAdt(Box::new(self.expr(&items[1])?), arms))
    }

    // (print e) is (print e (end)). (print e e) conses onto the rest of the output stream.
    fn print_form(&self, s: &Sexp) -> Result<ExprKind, Error> {
        let Sexp::List(items, _) = s else { unreachable!("keyword forms are lists") };
        match items.len() {
            2 => Ok(ExprKind::Print(Box::new(self.expr(&items[1])?), Box::new(self.end_at(items[1].pos())))),
            3 => Ok(ExprKind::Print(Box::new(self.expr(&items[1])?), Box::new(self.expr(&items[2])?))),
            _ => self.error(s.pos(), "expected `(print e)` or `(print e e)`"),
        }
    }

    fn end_at(&self, pos: usize) -> Expr {
        Expr { kind: ExprKind::End, pos }
    }

    // (println e) is (println e (end)). (println e e) writes one line and then the rest.
    fn println_form(&self, s: &Sexp) -> Result<ExprKind, Error> {
        let Sexp::List(items, _) = s else { unreachable!("keyword forms are lists") };
        match items.len() {
            2 => Ok(ExprKind::PrintLn(Box::new(self.expr(&items[1])?), Box::new(self.end_at(items[1].pos())))),
            3 => Ok(ExprKind::PrintLn(Box::new(self.expr(&items[1])?), Box::new(self.expr(&items[2])?))),
            _ => self.error(s.pos(), "expected `(println e)` or `(println e e)`"),
        }
    }
}

fn array_form(word: &str) -> Option<ArrayForm> {
    Some(match word {
        "array" => ArrayForm::New,
        "len" => ArrayForm::Len,
        "get" => ArrayForm::Get,
        "set" => ArrayForm::Set,
        "push" => ArrayForm::Push,
        "pop" => ArrayForm::Pop,
        _ => return None,
    })
}


#[cfg(test)]
mod tests {
    use super::*;

    const FIB: &str = "
        ; Tree-recursive Fibonacci.
        (def (fib (n Nat)) Nat
          (match n
            (0 0)
            (1 1)
            (n (+ (fib (- n 1)) (fib (- n 2))))))

        (def (main) Nat (fib 10))
    ";

    // Parses src and prints each definition on its own line.
    fn show(src: &str) -> String {
        parse(src).unwrap().defs.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n")
    }

    // Parses one expression, as the body of a definition, and prints it.
    fn show_expr(src: &str) -> String {
        parse(&format!("(def (main) Nat {src})")).unwrap().defs[0].body.to_string()
    }

    fn error(src: &str) -> String {
        match parse(src) {
            Err(e) => e.0,
            Ok(_) => panic!("expected an error for {src:?}"),
        }
    }

    #[test]
    fn parses_fib() {
        let defs = parse(FIB).unwrap().defs;
        assert_eq!(defs.len(), 2);
        assert_eq!(defs[0].params, vec![("n".to_string(), Type::Nat)]);
        assert_eq!(
            show(FIB),
            "(def (fib (n Nat)) Nat (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))\n\
             (def (main) Nat (fib 10))"
        );
    }

    #[test]
    fn printing_round_trips() {
        let printed = show(FIB);
        assert_eq!(show(&printed), printed);
    }

    #[test]
    fn quantities_parse_and_print() {
        let src = "(def (f (ω xs Array) (n Nat)) Nat (let (1 y (len xs)) ((fn (w z Nat) (+ z z)) (+ y n))))";
        let def = &parse(src).unwrap().defs[0];
        assert_eq!(def.params, vec![("xs".to_string(), Type::Array), ("n".to_string(), Type::Nat)]);
        assert_eq!(def.param_quantities, vec![("xs".to_string(), "ω".to_string())]);
        let printed = show(src);
        assert_eq!(printed, src);
        assert_eq!(show(&printed), printed);
    }

    #[test]
    fn multi_bind_let_is_core_error() {
        // Multi-bind sugar is expanded in `desugar`, not here.
        assert!(
            error("(def (main) Nat (let ((x 1) (y 2)) (+ x y)))").contains("multi-bind `let` must be desugared first")
        );
    }

    #[test]
    fn multiply_parses() {
        assert_eq!(show_expr("(* 3 4)"), "(* 3 4)");
    }

    #[test]
    fn application_is_curried() {
        assert_eq!(show_expr("(f a b c)"), "(((f a) b) c)");
        assert_eq!(show_expr("((fn (x Nat) x) 1)"), "((fn (x Nat) x) 1)");
    }

    #[test]
    fn every_form() {
        assert_eq!(show_expr("(let (x 1) (pair x true))"), "(let (x 1) (pair x true))");
        assert_eq!(show_expr("(array 3)"), "(array 3)");
        assert_eq!(show_expr("(link 1 (link 2 (end)))"), "(link 1 (link 2 (end)))");
        assert_eq!(show_expr("(get (set (array 2 0) 1 x) 1)"), "(get (set (array 2 0) 1 x) 1)");
        assert_eq!(show_expr("(let ((v a) (pop (push (array 0 0) 1))) (len a))"), "(let ((v a) (pop (push (array 0 0) 1))) (len a))");
        assert_eq!(show_expr("(let ((a _) p) a)"), "(let ((a _) p) a)");
        assert_eq!(show_expr("(if (< a b) (== a 0) false)"), "(if (< a b) (== a 0) false)");
        assert_eq!(show_expr("(match n (_ 7))"), "(match n (_ 7))");
        assert_eq!(
            show("(def (f (g (-> Nat Nat)) (p (Pair Nat Bool))) Nat (g 1))"),
            "(def (f (g (-> Nat Nat)) (p (Pair Nat Bool))) Nat (g 1))"
        );
    }

    #[test]
    fn markers() {
        let src = "(mark (from loop) (mark 2 (def (main) Nat (mark (sugar (unless c)) (if true 1 (mark x 2))))))";
        assert_eq!(show(src), src);
        let def = parse(src).unwrap().defs.remove(0);
        assert_eq!(def.marks.len(), 2);
        // Stripping gives the program written without markers, positions aside.
        assert_eq!(def.strip_marks().to_string(), "(def (main) Nat (if true 1 2))");
        assert!(error("(def (main) Nat (mark x))").contains("expected `(mark M e)`"));
        assert!(error("(mark x)").contains("expected `(mark M (def …))`"));
        assert!(error("(def (main) Nat (fn (mark Nat) 1))").contains("`mark` is a keyword"));
    }

    #[test]
    fn records_positions() {
        let defs = parse("(def (main) Nat\n  (f x))").unwrap().defs;
        assert_eq!(line_col("(def (main) Nat\n  (f x))", defs[0].body.pos), (2, 3));
    }

    #[test]
    fn errors() {
        assert!(error("(fib 10)").contains("1:1: expected a definition"));
        assert!(error("(def (main) Nat (let 1))").contains("1:17: expected `(let"));
        // `(f)` is a nullary call since gap-closing C1, the same as bare `f`, so it is not an error.
        assert_eq!(show_expr("(f)"), show_expr("f"));
        assert!(error("(def (main) Nat ())").contains("`()` is not an expression"));
        assert!(error("(def (main) Int 1)").contains("expected a type"));
        assert!(error("(def (main) Nat (fn (if Nat) 1))").contains("`if` is a keyword"));
        // Hyphenated names are allowed (sugar Phase 5); other punctuation is not.
        assert_eq!(show_expr("x-y"), "x-y");
        assert!(error("(def (main) Nat x.y)").contains("`x.y` is not a name"));
        assert!(error("(def (main) Nat _)").contains("`_` can't be used as a value"));
        assert!(error("(def (main) Nat 4294967296)").contains("not a Nat below 2^32"));
        assert!(error("(def (main) Nat (def (f) Nat 1))").contains("only appear at the top level"));
        assert!(error("(def (main) Nat (fib 10)").contains("never closed"));
    }

    #[test]
    fn match_errors() {
        // Arms from 1 are a match on a length; arms from 0 must go 0, 1, 2, ….
        assert!(error("(def (main) Nat (match n (1 a) (3 b) (n c)))").contains("expected the arm for 2"));
        assert!(error("(def (main) Nat (match (f 1) (1 a) (m b)))").contains("names an implicit parameter"));
        assert!(error("(def (main) Nat (match n (0 a) (2 b) (n c)))").contains("expected the arm for 1"));
        assert!(error("(def (main) Nat (match n (0 a) (1 b)))").contains("the last arm must bind a name"));
        assert!(error("(def (main) Nat (match n (k a) (n b)))").contains("only the last arm can bind a name"));
        assert!(error("(def (main) Nat (match n))").contains("at least one arm"));
    }
}
