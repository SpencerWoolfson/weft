//! The printer: a main-language program (the `sugar` tree read from a `.sexpr` file) written out
//! in the surface syntax (work/surface-syntax.md §10.4, step 4).
//!
//! Its job is the inverse of `parse`: reading the printed text back must give the same core as
//! the `.sexpr` did, up to the renaming of [`surface_name`] and `mark`s (which only record where
//! sugar came from). `compiler/tests/surface_programs.rs` checks that for every ported program.
//! The printer also ports the corpus (`examples/port.rs`), and is the start of a formatter.

use sexp::{Error, Sexp, line_col, quote};
use sugar::{Binding, CondArm, Expr, ExprKind, Item, MatchArm, Module};

use crate::parse::binary_op;
use crate::pattern::Enums;

/// Words that are names in the core but keywords on the surface.
const SURFACE_ONLY_KEYWORDS: [&str; 5] = ["shared", "once", "erased", "enum", "else"];

const INDENT: usize = 4;
// An `if` whose parts fit on one line is printed on one line when it is at most this wide.
const INLINE_WIDTH: usize = 60;

// Precedence levels, matching the parser: a closure is loosest, then the binary operators at 1 to
// 9 (`binary_op`), then `!`, then calls and everything that can be called.
const CLOSURE: u8 = 0;
const NOT: u8 = 10;
const POSTFIX: u8 = 11;

/// A core name as the surface writes it: `-` becomes `_` (`sum-range` is `sum_range`), and a
/// word that is a keyword only on the surface gets a `_` after it (`shared` is `shared_`).
/// Anything that isn't a name, such as `-`, `->` or `-3w`, is returned unchanged.
pub fn surface_name(core: &str) -> String {
    if !is_name(core) {
        return core.to_string();
    }
    let mut name = core.replace('-', "_");
    if SURFACE_ONLY_KEYWORDS.contains(&name.as_str()) {
        name.push('_');
    }
    name
}

fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
}

/// Prints `module`, read from `src`, as a `.wf` program. Comments on their own line at the top
/// level move along as `//` comments; comments inside a definition are dropped.
pub fn print_module(module: &Module, src: &str) -> Result<String, Error> {
    // Structs print by field name, so the printer needs every struct's fields.
    let datas: Vec<Sexp> = module.items.iter().filter_map(|i| if let Item::Data { raw } = i { Some(raw.clone()) } else { None }).collect();
    let p = Printer { src, enums: Enums::from_data(&datas) };
    let comments = top_level_comments(src);
    let mut out = String::new();
    let mut next_comment = 0;
    for item in &module.items {
        let pos = item_pos(item);
        let mut wrote_comment = false;
        while next_comment < comments.len() && comments[next_comment].0 < pos {
            out.push_str(&comments[next_comment].1);
            out.push('\n');
            next_comment += 1;
            wrote_comment = true;
        }
        if wrote_comment {
            // Keep a blank line between a file's header comment and the code, as the sources do,
            // unless the comment was directly above the item in the source.
            if !comment_touches(src, comments[next_comment - 1].0, pos) {
                out.push('\n');
            }
        }
        out.push_str(&p.item(item)?);
        out.push_str("\n\n");
    }
    for (_, c) in &comments[next_comment..] {
        out.push_str(c);
        out.push('\n');
    }
    while out.ends_with("\n\n") {
        out.pop();
    }
    Ok(out)
}

fn item_pos(item: &Item) -> usize {
    match item {
        Item::Def { pos, .. } | Item::Mark { pos, .. } => *pos,
        Item::Data { raw } | Item::Other(raw) => raw.pos(),
    }
}

// Each comment that starts a line (`; text`), with its offset, as `// text`.
fn top_level_comments(src: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut offset = 0;
    for line in src.split_inclusive('\n') {
        if let Some(rest) = line.strip_prefix(';') {
            let text = rest.trim_start_matches(';').trim_end();
            let text = text.strip_prefix(' ').unwrap_or(text);
            out.push((offset, if text.is_empty() { "//".to_string() } else { format!("// {text}") }));
        }
        offset += line.len();
    }
    out
}

// Whether only the comment's own line separates it from the item at `pos`.
fn comment_touches(src: &str, comment: usize, pos: usize) -> bool {
    src[comment..pos].matches('\n').count() <= 1
}

struct Printer<'a> {
    src: &'a str,
    enums: Enums,
}

fn pad(n: usize) -> String {
    " ".repeat(n)
}

fn parens_if(text: String, needed: bool) -> String {
    if needed { format!("({text})") } else { text }
}

/// The surface operator and level for a core word used as a binary operator.
fn infix(word: &str) -> Option<(u8, &'static str)> {
    match word {
        "or" => Some((1, "||")),
        "and" => Some((2, "&&")),
        // The parser's table maps a surface symbol to a core word; the two are equal for every
        // operator but `||` and `&&`, so look the word up as a symbol and check it maps to itself.
        w => binary_op(w).filter(|(_, core)| *core == w),
    }
}

impl Printer<'_> {
    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    // ---------------------------------------------------------------------------------------------
    // Items

    fn item(&self, item: &Item) -> Result<String, Error> {
        match item {
            Item::Def { params, result, body, pos, .. } => self.def(params, result, body, *pos),
            Item::Data { raw } => self.data(raw),
            Item::Mark { pos, .. } => self.error(*pos, "a `mark` has no surface form"),
            Item::Other(s) => self.error(s.pos(), "no surface form for this top-level form"),
        }
    }

    // `(def (f (? n Nat) (x A) (ω y B)) R e)` as `fn f<n: Nat>(x: A, shared y: B) -> R { e }`.
    fn def(&self, params: &Sexp, result: &Sexp, body: &Expr, pos: usize) -> Result<String, Error> {
        let Sexp::List(head, _) = params else {
            return self.error(pos, "expected `(name params …)`");
        };
        let Some((Sexp::Atom(name, _), params)) = head.split_first() else {
            return self.error(pos, "expected `(name params …)`");
        };
        let mut generics = Vec::new();
        let mut explicit = Vec::new();
        for p in params {
            match p {
                Sexp::List(items, _) if matches!(items.first(), Some(Sexp::Atom(q, _)) if q == "?") => {
                    let [_, Sexp::Atom(n, _), t] = items.as_slice() else {
                        return self.error(p.pos(), "expected `(? n T)`");
                    };
                    // `(? A Type)` is `<A>`; `(? n Nat)` is `<n: Nat>`.
                    if matches!(t, Sexp::Atom(k, _) if k == "Type") {
                        generics.push(surface_name(n));
                    } else {
                        generics.push(format!("{}: {}", surface_name(n), self.ty(t, 0)?));
                    }
                }
                Sexp::List(items, _) => explicit.push(self.binder(items, p.pos())?),
                _ => return self.error(p.pos(), "expected `(x T)`"),
            }
        }
        let generics = if generics.is_empty() { String::new() } else { format!("<{}>", generics.join(", ")) };
        Ok(format!(
            "fn {}{generics}({}) -> {} {}",
            surface_name(name),
            explicit.join(", "),
            self.ty(result, 0)?,
            self.braced(body, 0)?
        ))
    }

    // `(x T)` as `x: T`, `(q x T)` as `shared x: T`.
    fn binder(&self, items: &[Sexp], pos: usize) -> Result<String, Error> {
        match items {
            [Sexp::Atom(x, _), t] => Ok(format!("{}: {}", surface_name(x), self.ty(t, 0)?)),
            [Sexp::Atom(q, qpos), Sexp::Atom(x, _), t] => {
                Ok(format!("{} {}: {}", self.quantity(q, *qpos)?, surface_name(x), self.ty(t, 0)?))
            }
            _ => self.error(pos, "expected `(x T)` or `(q x T)`"),
        }
    }

    fn quantity(&self, q: &str, pos: usize) -> Result<&'static str, Error> {
        match q {
            "ω" | "w" => Ok("shared"),
            "1" => Ok("once"),
            "0" => Ok("erased"),
            _ => self.error(pos, format!("`{q}` isn't one of the quantities 0, 1, ω")),
        }
    }

    // `(data List (Nil) (Cons Nat List))` as an `enum` with one variant per line, and
    // `(struct Person (name String) (age Nat))` as a `struct` with one field per line.
    fn data(&self, raw: &Sexp) -> Result<String, Error> {
        let Sexp::List(items, pos) = raw else { unreachable!("sugar keeps `(data …)` as a list") };
        let is_struct = matches!(items.first(), Some(Sexp::Atom(h, _)) if h == "struct");
        let [_, header, ctors @ ..] = items.as_slice() else {
            return self.error(*pos, "expected `(data Name (Ctor T …) …)`");
        };
        // `List`, or `(List A)` as `List<A>`.
        let header = match header {
            Sexp::Atom(name, _) => surface_name(name),
            Sexp::List(parts, _) if parts.iter().all(|p| matches!(p, Sexp::Atom(..))) && !parts.is_empty() => {
                let names: Vec<String> = parts.iter().map(|p| surface_name(&p.to_string())).collect();
                format!("{}<{}>", names[0], names[1..].join(", "))
            }
            _ => return self.error(*pos, "expected `(data Name (Ctor T …) …)`"),
        };
        if is_struct {
            let mut out = format!("struct {header} {{\n");
            for f in ctors {
                let Sexp::List(parts, fpos) = f else { return self.error(f.pos(), "expected `(field T)`") };
                let [Sexp::Atom(field, _), ty] = parts.as_slice() else { return self.error(*fpos, "expected `(field T)`") };
                out.push_str(&format!("{}{}: {},\n", pad(INDENT), surface_name(field), self.ty(ty, 0)?));
            }
            out.push('}');
            return Ok(out);
        }
        let mut out = format!("enum {header} {{\n");
        for c in ctors {
            let Sexp::List(parts, cpos) = c else {
                return self.error(c.pos(), "expected `(Ctor T …)`");
            };
            let Some((Sexp::Atom(ctor, _), fields)) = parts.split_first() else {
                return self.error(*cpos, "expected `(Ctor T …)`");
            };
            out.push_str(&pad(INDENT));
            out.push_str(&surface_name(ctor));
            if !fields.is_empty() {
                let fields = fields.iter().map(|f| self.ty(f, 0)).collect::<Result<Vec<_>, _>>()?;
                out.push_str(&format!("({})", fields.join(", ")));
            }
            out.push_str(",\n");
        }
        out.push('}');
        Ok(out)
    }

    // ---------------------------------------------------------------------------------------------
    // Types

    // `level` 0 allows an arrow; 1 needs one in parentheses (the left of an arrow).
    fn ty(&self, t: &Sexp, level: u8) -> Result<String, Error> {
        sexp::deep(|| self.ty_node(t, level))
    }

    fn ty_node(&self, t: &Sexp, level: u8) -> Result<String, Error> {
        let Sexp::List(items, pos) = t else {
            return match t {
                Sexp::Atom(a, _) => Ok(surface_name(a)),
                _ => self.error(t.pos(), "expected a type"),
            };
        };
        let Some((Sexp::Atom(head, _), args)) = items.split_first() else {
            return self.error(*pos, "expected a type");
        };
        Ok(match (head.as_str(), args) {
            ("->", [a, b]) => parens_if(format!("{} -> {}", self.ty(a, 1)?, self.ty(b, 0)?), level > 0),
            ("Vec", [n, elem]) => format!("Vec<{}, {}>", self.ty(elem, 0)?, self.ty(n, 0)?),
            ("+", [a, b]) => parens_if(format!("{} + {}", self.ty(a, 1)?, self.ty(b, 2)?), level > 1),
            ("Pair", [_, _]) => {
                let mut parts = Vec::new();
                let mut rest = t;
                // `(Pair A (Pair B C))` as `(A, B, C)`, which the parser nests the same way.
                while let Sexp::List(xs, _) = rest
                    && let [Sexp::Atom(h, _), a, b] = xs.as_slice()
                    && h == "Pair"
                {
                    parts.push(self.ty(a, 0)?);
                    rest = b;
                }
                parts.push(self.ty(rest, 0)?);
                format!("({})", parts.join(", "))
            }
            _ => {
                let args = args.iter().map(|a| self.ty(a, 0)).collect::<Result<Vec<_>, _>>()?;
                format!("{}<{}>", surface_name(head), args.join(", "))
            }
        })
    }

    // ---------------------------------------------------------------------------------------------
    // Expressions

    /// `e` in braces, on lines of its own: a function body, or a branch of a multi-line `if`.
    fn braced(&self, e: &Expr, ind: usize) -> Result<String, Error> {
        Ok(format!("{{\n{}\n{}}}", self.block_lines(e, ind + INDENT)?, pad(ind)))
    }

    /// The inside of a block at indentation `ind`: one line per `let`, then the value.
    fn block_lines(&self, e: &Expr, ind: usize) -> Result<String, Error> {
        let mut lines = Vec::new();
        let mut e = e;
        loop {
            match &e.kind {
                ExprKind::Let { quantity, pattern, value, body, binding_pos, .. } => {
                    lines.push(self.let_line(quantity.as_deref(), pattern, value, *binding_pos, ind)?);
                    e = body;
                }
                ExprKind::MultiLet { bindings, body, .. } => {
                    for Binding { quantity, pattern, value, pos } in bindings {
                        lines.push(self.let_line(quantity.as_ref(), pattern, value, *pos, ind)?);
                    }
                    e = body;
                }
                _ => break,
            }
        }
        lines.push(format!("{}{}", pad(ind), self.expr(e, CLOSURE, ind)?));
        Ok(lines.join("\n"))
    }

    fn let_line(&self, quantity: Option<&Sexp>, pattern: &Sexp, value: &Expr, pos: usize, ind: usize) -> Result<String, Error> {
        let q = match quantity {
            Some(Sexp::Atom(q, qpos)) => format!("{} ", self.quantity(q, *qpos)?),
            Some(other) => return self.error(other.pos(), "expected a quantity"),
            None => String::new(),
        };
        let pattern = match pattern {
            Sexp::Atom(x, _) => surface_name(x),
            Sexp::List(xs, _) => {
                let names = xs.iter().map(|x| self.pattern_name(x)).collect::<Result<Vec<_>, _>>()?;
                format!("({})", names.join(", "))
            }
            Sexp::Str(..) => return self.error(pos, "expected a name or `(x y)`"),
        };
        Ok(format!("{}let {q}{pattern} = {};", pad(ind), self.expr(value, CLOSURE, ind)?))
    }

    fn pattern_name(&self, s: &Sexp) -> Result<String, Error> {
        match s {
            Sexp::Atom(x, _) => Ok(surface_name(x)),
            _ => self.error(s.pos(), "patterns inside patterns have no surface form yet"),
        }
    }

    /// `e` as text that parses back to it where an expression of at least `level` is needed.
    /// `ind` is the indentation of the line it starts on, for the lines of a block or `match`.
    fn expr(&self, e: &Expr, level: u8, ind: usize) -> Result<String, Error> {
        sexp::deep(|| self.expr_node(e, level, ind))
    }

    fn expr_node(&self, e: &Expr, level: u8, ind: usize) -> Result<String, Error> {
        Ok(match &e.kind {
            ExprKind::Atom(a) => {
                if infix(a).is_some() || matches!(a.as_str(), "not" | "if" | "pair" | "vec") {
                    return self.error(e.pos, format!("`{a}` can't be passed as a value on the surface; write a closure"));
                }
                surface_name(a)
            }
            ExprKind::Str(s) => quote(s),
            ExprKind::Nullary(name) => surface_name(name),
            ExprKind::Not(x) => parens_if(format!("!{}", self.expr(x, NOT, ind)?), level > NOT),
            ExprKind::Cmp { op, left, right } => self.binary(op, left, right, level, ind, e.pos)?,
            ExprKind::Form { head, args } => self.form(head, args, level, ind, e.pos)?,
            ExprKind::App(items) => {
                let (f, args) = items.split_first().expect("an application has a head");
                match self.struct_of(f) {
                    Some((name, fields)) => self.struct_literal(name, fields, args, e.pos, ind)?,
                    None => self.call(&self.expr(f, POSTFIX, ind)?, args, ind)?,
                }
            }
            ExprKind::Fn { .. } => parens_if(self.closure(e, ind)?, level > CLOSURE),
            ExprKind::Let { .. } | ExprKind::MultiLet { .. } => self.braced(e, ind)?,
            ExprKind::Match { scrutinee, arms, .. } => self.match_expr(scrutinee, arms, ind)?,
            ExprKind::Cond { arms, .. } => self.cond(arms, ind)?,
            ExprKind::Fold { which, op, init, list, .. } => {
                self.call(which, &[(**op).clone(), (**init).clone(), (**list).clone()], ind)?
            }
            ExprKind::Sort { args, .. } => self.call("sort", args, ind)?,
            ExprKind::SortVec { value, .. } => self.call("sort", std::slice::from_ref(value), ind)?,
            ExprKind::Top { k, args } => format!("top({k}, {})", self.args(args, ind)?),
            ExprKind::TopVec { k, value, .. } => format!("top({k}, {})", self.expr(value, CLOSURE, ind)?),
            ExprKind::Mark { .. } => return self.error(e.pos, "a `mark` has no surface form"),
            ExprKind::Passthrough(s) => return self.error(s.pos(), format!("no surface form for `{s}`")),
        })
    }

    // The struct `f` builds, with its fields, when `f` is a struct's constructor, `Person.mk`.
    // `'e` ties the result to both `self` and `f`: the name borrows from `f`, the fields from
    // `self`. Without it, Rust would assume the result borrows from `self` only.
    fn struct_of<'e>(&'e self, f: &'e Expr) -> Option<(&'e str, &'e [String])> {
        let ExprKind::Atom(ctor) = &f.kind else { return None };
        let name = self.enums.shown(ctor);
        if name == ctor.as_str() {
            return None;
        }
        Some((name, self.enums.struct_fields(name)?))
    }

    // `(Person.mk "ada" age)` as `Person { name: "ada", age }`.
    fn struct_literal(&self, name: &str, fields: &[String], args: &[Expr], pos: usize, ind: usize) -> Result<String, Error> {
        if args.len() != fields.len() {
            return self.error(pos, format!("a `{name}` built from only some of its fields has no surface form; write a closure"));
        }
        let mut parts = Vec::new();
        for (f, a) in fields.iter().zip(args) {
            let value = self.expr(a, CLOSURE, ind)?;
            parts.push(if value == surface_name(f) { value } else { format!("{}: {value}", surface_name(f)) });
        }
        Ok(format!("{} {{ {} }}", surface_name(name), parts.join(", ")))
    }

    fn args(&self, args: &[Expr], ind: usize) -> Result<String, Error> {
        let args = args.iter().map(|a| self.expr(a, CLOSURE, ind)).collect::<Result<Vec<_>, _>>()?;
        Ok(args.join(", "))
    }

    fn call(&self, f: &str, args: &[Expr], ind: usize) -> Result<String, Error> {
        Ok(format!("{f}({})", self.args(args, ind)?))
    }

    fn binary(&self, word: &str, left: &Expr, right: &Expr, level: u8, ind: usize, pos: usize) -> Result<String, Error> {
        let Some((op_level, _)) = infix(word) else {
            return self.error(pos, format!("`{word}` isn't a binary operator"));
        };
        let sym = match word {
            "or" => "||",
            "and" => "&&",
            w => w,
        };
        // Left-associative: the left side may hold the same operator, the right side may not.
        // Comparisons don't chain, so neither side may hold one.
        let left_level = if op_level == 3 { 4 } else { op_level };
        let text = format!(
            "{} {sym} {}",
            operand(self.expr(left, left_level, ind)?),
            operand(self.expr(right, op_level + 1, ind)?)
        );
        Ok(parens_if(text, level > op_level))
    }

    fn form(&self, head: &Sexp, args: &[Expr], level: u8, ind: usize, pos: usize) -> Result<String, Error> {
        let Sexp::Atom(word, _) = head else { return self.error(pos, "expected an operator") };
        match (word.as_str(), args) {
            (w, [a, b]) if infix(w).is_some() => self.binary(w, a, b, level, ind, pos),
            ("if", [c, t, f]) => self.if_expr(c, t, f, ind),
            ("pair", [_, _]) => {
                // `(pair a (pair b c))` as `(a, b, c)`.
                let mut parts = vec![self.expr(&args[0], CLOSURE, ind)?];
                let mut rest = &args[1];
                while let ExprKind::Form { head: Sexp::Atom(h, _), args } = &rest.kind
                    && h == "pair"
                    && args.len() == 2
                {
                    parts.push(self.expr(&args[0], CLOSURE, ind)?);
                    rest = &args[1];
                }
                parts.push(self.expr(rest, CLOSURE, ind)?);
                Ok(format!("({})", parts.join(", ")))
            }
            ("vec", _) => Ok(format!("[{}]", self.args(args, ind)?)),
            (w, _) => self.call(&surface_name(w), args, ind),
        }
    }

    // Nested `fn`s as one closure: `(fn x (fn (y Nat) e))` as `|x, y: Nat| e`.
    fn closure(&self, e: &Expr, ind: usize) -> Result<String, Error> {
        let mut binders = Vec::new();
        let mut e = e;
        while let ExprKind::Fn { binder, body, .. } = &e.kind {
            binders.push(match binder {
                Sexp::Atom(x, _) => surface_name(x),
                Sexp::List(items, _) if items.len() == 2 => self.binder(items, binder.pos())?,
                _ => return self.error(binder.pos(), "a closure's parameter takes no quantity on the surface"),
            });
            e = body;
        }
        Ok(format!("|{}| {}", binders.join(", "), self.expr(e, CLOSURE, ind)?))
    }

    // `if c { a } else { b }` on one line when it is short and its parts are, else one part per
    // line, with `else if` for an `if` in the last branch.
    fn if_expr(&self, c: &Expr, t: &Expr, f: &Expr, ind: usize) -> Result<String, Error> {
        let cond = self.expr(c, CLOSURE, ind)?;
        let then = self.expr(t, CLOSURE, ind)?;
        let other = self.expr(f, CLOSURE, ind)?;
        let one_line = format!("if {cond} {{ {then} }} else {{ {other} }}");
        let simple = |s: &str| !s.contains('\n');
        if simple(&one_line) && one_line.len() <= INLINE_WIDTH && !is_if(f) {
            return Ok(one_line);
        }
        let mut out = format!("if {cond} {}", self.braced(t, ind)?);
        let mut f = f;
        while let ExprKind::Form { head: Sexp::Atom(h, _), args } = &f.kind
            && h == "if"
            && args.len() == 3
        {
            out.push_str(&format!(
                " else if {} {}",
                self.expr(&args[0], CLOSURE, ind)?,
                self.braced(&args[1], ind)?
            ));
            f = &args[2];
        }
        out.push_str(&format!(" else {}", self.braced(f, ind)?));
        Ok(out)
    }

    fn cond(&self, arms: &[CondArm], ind: usize) -> Result<String, Error> {
        let mut out = String::new();
        for (i, arm) in arms.iter().enumerate() {
            match arm {
                CondArm::Branch { test, body, .. } => {
                    let word = if i == 0 { "if" } else { " else if" };
                    out.push_str(&format!("{word} {} {}", self.expr(test, CLOSURE, ind)?, self.braced(body, ind)?));
                }
                CondArm::Else { body, .. } => out.push_str(&format!(" else {}", self.braced(body, ind)?)),
            }
        }
        Ok(out)
    }

    fn match_expr(&self, scrutinee: &Expr, arms: &[MatchArm], ind: usize) -> Result<String, Error> {
        let mut out = format!("match {} {{\n", self.expr(scrutinee, CLOSURE, ind)?);
        let inner = ind + INDENT;
        for arm in arms {
            let MatchArm::Arm { pattern, body, pos } = arm else {
                let MatchArm::ExprOnly(e) = arm else { unreachable!() };
                return self.error(e.pos, "expected `(pattern e)`");
            };
            let pattern = match pattern {
                Sexp::Atom(a, _) => surface_name(a),
                Sexp::List(parts, _) => {
                    let names = parts.iter().map(|p| self.pattern_name(p)).collect::<Result<Vec<_>, _>>()?;
                    let (ctor, fields) = names.split_first().expect("a constructor pattern has a name");
                    let shown = self.enums.shown(ctor);
                    match self.enums.struct_fields(shown) {
                        // `(Person.mk _ age)` as `Person { age, .. }`.
                        Some(names) if shown != ctor => {
                            let mut parts: Vec<String> = names
                                .iter()
                                .zip(fields)
                                .filter(|(_, b)| *b != "_")
                                .map(|(n, b)| if surface_name(n) == *b { b.clone() } else { format!("{}: {b}", surface_name(n)) })
                                .collect();
                            if fields.iter().any(|b| b == "_") {
                                parts.push("..".to_string());
                            }
                            format!("{} {{ {} }}", surface_name(shown), parts.join(", "))
                        }
                        _ if fields.is_empty() => ctor.clone(),
                        _ => format!("{ctor}({})", fields.join(", ")),
                    }
                }
                Sexp::Str(..) => return self.error(*pos, "expected a pattern"),
            };
            out.push_str(&format!("{}{pattern} => {},\n", pad(inner), self.expr(body, CLOSURE, inner)?));
        }
        out.push_str(&format!("{}}}", pad(ind)));
        Ok(out)
    }
}

// An `if`, `match` or block as an operator's operand, in parentheses. The parser doesn't need
// them, but `if b { 1 } else { 0 } + f(x)` reads to a Rust programmer as if the `+ f(x)` were in
// the `else`, and `} else { 0 } + f(x)` as a statement followed by `+ f(x)`.
fn operand(text: String) -> String {
    let primary = text.starts_with("if ") || text.starts_with("match ") || text.starts_with('{');
    parens_if(text, primary)
}

fn is_if(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Form { head: Sexp::Atom(h, _), args } if h == "if" && args.len() == 3)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wf(sexpr: &str) -> String {
        let module = sugar::parse(sexpr).unwrap();
        print_module(&module, sexpr).unwrap_or_else(|e| panic!("{e}"))
    }

    #[test]
    fn names() {
        assert_eq!(surface_name("sum-range"), "sum_range");
        assert_eq!(surface_name("shared"), "shared_");
        assert_eq!(surface_name("-3w"), "-3w");
        assert_eq!(surface_name("->"), "->");
    }

    #[test]
    fn a_small_program() {
        let src = "; Sums a list.\n\n(data List (Nil) (Cons Nat List))\n\n(def (sum (xs List)) Nat\n  (match xs ((Nil) 0) ((Cons x rest) (+ x (sum rest)))))\n";
        assert_eq!(
            wf(src),
            "// Sums a list.\n\nenum List {\n    Nil,\n    Cons(Nat, List),\n}\n\nfn sum(xs: List) -> Nat {\n    match xs {\n        Nil => 0,\n        Cons(x, rest) => x + sum(rest),\n    }\n}\n"
        );
    }

    #[test]
    fn structs_print_by_field_name() {
        let src = "(struct Person (name String) (age Nat))\n(def (f (p Person)) Nat (match p ((Person.mk _ age) age)))\n(def (g (age Nat)) Person (Person.mk \"ada\" age))\n";
        let out = wf(src);
        assert_eq!(
            out,
            "struct Person {\n    name: String,\n    age: Nat,\n}\n\nfn f(p: Person) -> Nat {\n    match p {\n        Person { age, .. } => age,\n    }\n}\n\nfn g(age: Nat) -> Person {\n    Person { name: \"ada\", age }\n}\n"
        );
        // Reading it back gives the core it was printed from.
        let back: Vec<String> = crate::parse(&out).unwrap().iter().map(|s| s.to_string()).collect();
        let core: Vec<String> = sexp::read(src).unwrap().iter().map(|s| s.to_string()).collect();
        assert_eq!(back, core);
    }

    #[test]
    fn precedence_needs_parentheses_only_where_the_parser_would_differ() {
        let body = |e: &str| {
            let out = wf(&format!("(def (main) Nat {e})"));
            out.lines().nth(1).unwrap().trim().to_string()
        };
        assert_eq!(body("(* (+ a b) c)"), "(a + b) * c");
        assert_eq!(body("(- a (- b c))"), "a - (b - c)");
        assert_eq!(body("(- (- a b) c)"), "a - b - c");
        assert_eq!(body("(== (& x 1) 0)"), "x & 1 == 0");
        assert_eq!(body("(not (< a b))"), "!(a < b)");
        assert_eq!(body("(f (fn x (+ x 1)) (pair a (pair b c)))"), "f(|x| x + 1, (a, b, c))");
        assert_eq!(body("(if (< a b) a b)"), "if a < b { a } else { b }");
    }

    #[test]
    fn signatures_and_blocks() {
        assert_eq!(
            wf("(def (head (? n Nat) (ω v (Vec (+ n 1) Nat))) (-> Nat Nat) (let ((x r) v) (let (1 y x) y)))"),
            "fn head<n: Nat>(shared v: Vec<Nat, n + 1>) -> Nat -> Nat {\n    let (x, r) = v;\n    let once y = x;\n    y\n}\n"
        );
    }
}
