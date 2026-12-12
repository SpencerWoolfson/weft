//! The parser: tokens to core S-expressions (`grammar/Weft.cf`).
//!
//! Recursive descent, with precedence climbing for the binary operators. Each function names the
//! grammar rule it implements. What it builds is what the S-expression reader would give for the
//! same program written in the core: `a + b * c` becomes `(+ a (* b c))`, with each atom and list
//! at the offset of the surface text it came from (work/surface-syntax.md §10.2).
//!
//! Steps 2–3 of §10.4: declarations, expressions, blocks, patterns and types.

use std::collections::HashSet;

use sexp::{Error, Sexp, deep, fresh_stem, line_col};

use crate::lex::{Tok, Token, lex};
use crate::pattern::{Arm, Compiler, Enums, Pat, check_ctor, flat_pattern, is_flat, struct_ctor};

/// Parses a whole `.wf` program into core S-expressions: one `(def …)` or `(data …)` per item.
pub fn parse(src: &str) -> Result<Vec<Sexp>, Error> {
    let toks = lex(src)?;
    // Patterns need to know every enum's constructors (`Nil` is one, `m` binds a name), and an
    // enum may be declared after the functions that match on it, so read the enums first.
    let enums = read_enums(src, toks.clone())?;
    let mut p = Parser::from_tokens(src, toks, enums);
    let mut items = Vec::new();
    while p.peek() != &Tok::Eof {
        items.push(p.item()?);
    }
    Ok(items)
}

/// The first pass: parses every `enum` and skips every `fn`, from its name to its body's
/// closing brace. Errors in the skipped text are left for the second pass to report.
fn read_enums(src: &str, toks: Vec<Token>) -> Result<Enums, Error> {
    let mut p = Parser::from_tokens(src, toks, Enums::default());
    let mut data = Vec::new();
    while p.peek() != &Tok::Eof {
        if p.is_kw("enum") {
            data.push(p.enum_item()?);
            continue;
        }
        if p.is_kw("struct") {
            data.push(p.struct_item()?);
            continue;
        }
        p.bump();
        if p.toks[p.at - 1].tok == Tok::Kw("fn") {
            // Signatures hold no braces, so the body starts at the next `{`.
            while !matches!(p.peek(), Tok::Sym("{") | Tok::Eof) {
                p.bump();
            }
            let mut depth = 0;
            while p.peek() != &Tok::Eof {
                match p.bump().tok {
                    Tok::Sym("{") => depth += 1,
                    Tok::Sym("}") => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(Enums::from_data(&data))
}

/// Parses one expression. `enums` is a program of `enum` declarations giving the constructors in
/// scope, so that a bare `Nil` in a match arm is a constructor and a bare `m` binds a name.
pub fn parse_expr(src: &str, enums: &str) -> Result<Sexp, Error> {
    let enums = read_enums(enums, lex(enums)?)?;
    let mut p = Parser::from_tokens(src, lex(src)?, enums);
    let e = p.expr()?;
    p.expect_eof()?;
    Ok(e)
}

/// Parses one type.
pub fn parse_type(src: &str) -> Result<Sexp, Error> {
    let mut p = Parser::from_tokens(src, lex(src)?, Enums::default());
    let t = p.ty()?;
    p.expect_eof()?;
    Ok(t)
}

fn atom(text: &str, pos: usize) -> Sexp {
    Sexp::Atom(text.to_string(), pos)
}

/// The binary operators, loosest first (grammar levels Expr2 to Expr10), and the core word each
/// becomes. All are left-associative except comparisons, which don't chain.
pub(crate) fn binary_op(sym: &str) -> Option<(u8, &'static str)> {
    // `Some((level, word))`. Returning the word as `&'static str` lets callers keep it after the
    // token is gone, with no allocation.
    Some(match sym {
        "||" => (1, "or"),
        "&&" => (2, "and"),
        "==" => (3, "=="),
        "!=" => (3, "!="),
        "<" => (3, "<"),
        ">" => (3, ">"),
        "<=" => (3, "<="),
        ">=" => (3, ">="),
        "<u" => (3, "<u"),
        ">u" => (3, ">u"),
        "<=u" => (3, "<=u"),
        ">=u" => (3, ">=u"),
        "<s" => (3, "<s"),
        ">s" => (3, ">s"),
        "<=s" => (3, "<=s"),
        ">=s" => (3, ">=s"),
        "|" => (4, "|"),
        "^" => (5, "^"),
        "&" => (6, "&"),
        "<<" => (7, "<<"),
        ">>" => (7, ">>"),
        ">>u" => (7, ">>u"),
        ">>s" => (7, ">>s"),
        "+" => (8, "+"),
        "+u" => (8, "+u"),
        "+s" => (8, "+s"),
        "+%" => (8, "+%"),
        "-" => (8, "-"),
        "-u" => (8, "-u"),
        "-s" => (8, "-s"),
        "-%" => (8, "-%"),
        "*" => (9, "*"),
        "*u" => (9, "*u"),
        "*s" => (9, "*s"),
        "*%" => (9, "*%"),
        "/" => (9, "/"),
        "/u" => (9, "/u"),
        "/s" => (9, "/s"),
        "%" => (9, "%"),
        "%u" => (9, "%u"),
        "%s" => (9, "%s"),
        _ => return None,
    })
}

const COMPARISON: u8 = 3;

/// What [`Parser::postfix`] parsed: a call, or anything else. The pipe needs to know, because
/// `xs |> f(a)` adds `xs` to the call's arguments while `xs |> f` applies `f`.
enum Shape {
    Call,
    Other,
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    at: usize,
    enums: Enums,
    // For names that nested patterns need (`pattern::Compiler`): a stem found nowhere in the
    // source, and a counter.
    stem: String,
    next: usize,
}

impl<'a> Parser<'a> {
    fn from_tokens(src: &'a str, toks: Vec<Token>, enums: Enums) -> Self {
        Parser { src, toks, at: 0, enums, stem: fresh_stem(src), next: 0 }
    }

    // ---------------------------------------------------------------------------------------------
    // Tokens

    fn peek(&self) -> &Tok {
        &self.toks[self.at].tok
    }

    fn pos(&self) -> usize {
        self.toks[self.at].pos
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.at].clone();
        if t.tok != Tok::Eof {
            self.at += 1;
        }
        t
    }

    fn is_sym(&self, sym: &str) -> bool {
        matches!(self.peek(), Tok::Sym(s) if *s == sym)
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), Tok::Kw(k) if *k == kw)
    }

    fn eat_sym(&mut self, sym: &str) -> bool {
        let found = self.is_sym(sym);
        if found {
            self.bump();
        }
        found
    }

    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    fn found(&self) -> String {
        match self.peek() {
            Tok::Name(n) => format!("`{n}`"),
            Tok::Int(n) | Tok::Word(n) => format!("`{n}`"),
            Tok::Str(_) => "a string".to_string(),
            Tok::Kw(k) | Tok::Sym(k) => format!("`{k}`"),
            Tok::Eof => "the end of the file".to_string(),
        }
    }

    fn expect_sym(&mut self, sym: &str) -> Result<usize, Error> {
        let pos = self.pos();
        if self.eat_sym(sym) {
            return Ok(pos);
        }
        self.error(pos, format!("expected `{sym}`, found {}", self.found()))
    }

    fn expect_eof(&self) -> Result<(), Error> {
        match self.peek() {
            Tok::Eof => Ok(()),
            _ => self.error(self.pos(), format!("expected the end, found {}", self.found())),
        }
    }

    fn name(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Name(n) => {
                self.bump();
                Ok(atom(&n, pos))
            }
            _ => self.error(pos, format!("expected a name, found {}", self.found())),
        }
    }

    // `<` opening a type argument list. The lexer reads `<s` in `Vec<s>` as signed less-than, so
    // split it back into `<` and the name `s` (grammar note 2's twin for opening brackets).
    fn open_angle(&mut self) -> Result<(), Error> {
        let pos = self.pos();
        match self.peek() {
            Tok::Sym("<") => {
                self.bump();
                Ok(())
            }
            Tok::Sym(s @ ("<u" | "<s")) => {
                let letter = &s[1..];
                self.toks[self.at] = Token { tok: Tok::Name(letter.to_string()), pos: pos + 1 };
                Ok(())
            }
            _ => self.error(pos, format!("expected `<`, found {}", self.found())),
        }
    }

    // `>` closing a type argument list. `>>` closes two, so leave the second `>` for the outer
    // list, as Rust does (grammar note 2).
    fn close_angle(&mut self) -> Result<(), Error> {
        let pos = self.pos();
        match self.peek() {
            Tok::Sym(">") => {
                self.bump();
                Ok(())
            }
            Tok::Sym(">>") => {
                self.toks[self.at] = Token { tok: Tok::Sym(">"), pos: pos + 1 };
                Ok(())
            }
            _ => self.error(pos, format!("expected `>` to close the type arguments, found {}", self.found())),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // Items

    /// Item: a `fn`, an `enum` or a `struct`.
    fn item(&mut self) -> Result<Sexp, Error> {
        match self.peek() {
            Tok::Kw("fn") => self.fn_item(),
            Tok::Kw("enum") => self.enum_item(),
            Tok::Kw("struct") => self.struct_item(),
            Tok::Name(n) => match rust_item(n) {
                Some(hint) => self.error(self.pos(), hint),
                None => self.error(self.pos(), format!("expected `fn`, `enum` or `struct`, found {}", self.found())),
            },
            _ => self.error(self.pos(), format!("expected `fn`, `enum` or `struct`, found {}", self.found())),
        }
    }

    /// IFn: `fn f<n: Nat>(x: A, shared y: B) -> R { e }` becomes
    /// `(def (f (? n Nat) (x A) (ω y B)) R e)`. A single-letter length that appears in the
    /// signature without being declared is added as an implicit (decision 3).
    fn fn_item(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // `fn`
        let name = self.name()?;
        if let Sexp::Atom(n, npos) = &name
            && (sugar::words::is_core_head(n) || sugar::words::is_sugar_head(n))
        {
            return self.error(*npos, format!("`{n}` is a built-in operation, so a function can't be named `{n}`"));
        }
        let generics = self.generics()?;
        self.expect_sym("(")?;
        let params = self.comma_list(")", Self::param)?;
        if !self.is_sym("->") {
            return self.error(self.pos(), format!("expected `->` and the result type, found {}", self.found()));
        }
        self.bump();
        let result = self.ty()?;
        if !self.is_sym("{") {
            return self.error(self.pos(), format!("expected `{{` to start the body, found {}", self.found()));
        }
        let body = self.block()?;

        let declared: HashSet<String> = generics.iter().map(|(n, _, _)| n.clone()).collect();
        let mut lengths = Vec::new();
        for p in &params {
            // The type is the last item of `(x T)` or `(q x T)`.
            if let Sexp::List(items, _) = p {
                length_names(items.last().expect("a parameter has a type"), &mut lengths);
            }
        }
        length_names(&result, &mut lengths);
        let mut auto: Vec<Sexp> = Vec::new();
        for len in lengths {
            let Sexp::Atom(n, npos) = &len else { continue };
            if declared.contains(n) || auto.iter().any(|a| matches!(a, Sexp::Atom(m, _) if m == n)) {
                continue;
            }
            if n.chars().count() > 1 {
                return self.error(
                    *npos,
                    format!("`{n}` isn't declared: write `fn {}<{n}: Nat>(…)`; only single-letter lengths are declared for you", atom_text(&name)),
                );
            }
            auto.push(len.clone());
        }

        // A single capital letter used as a type in the signature, and neither declared nor an
        // enum, is a type parameter bound for you, as `A` is in `fn id(x: A) -> A`.
        let mut types = Vec::new();
        for p in &params {
            if let Sexp::List(items, _) = p {
                type_names(items.last().expect("a parameter has a type"), &mut types);
            }
        }
        type_names(&result, &mut types);
        let mut auto_types: Vec<Sexp> = Vec::new();
        for t in types {
            let Sexp::Atom(n, _) = &t else { continue };
            let single_capital = n.len() == 1 && n.starts_with(|c: char| c.is_ascii_uppercase());
            if single_capital
                && !declared.contains(n)
                && !self.enums.is_type(n)
                && !auto_types.iter().any(|a| matches!(a, Sexp::Atom(m, _) if m == n))
            {
                auto_types.push(t.clone());
            }
        }

        let mut head = vec![name];
        for (n, t, gpos) in generics {
            head.push(Sexp::List(vec![atom("?", gpos), atom(&n, gpos), t], gpos));
        }
        for a in auto_types {
            let apos = a.pos();
            head.push(Sexp::List(vec![atom("?", apos), a, atom("Type", apos)], apos));
        }
        for a in auto {
            let apos = a.pos();
            head.push(Sexp::List(vec![atom("?", apos), a, atom("Nat", apos)], apos));
        }
        head.extend(params);
        Ok(Sexp::List(vec![atom("def", pos), Sexp::List(head, pos), result, body], pos))
    }

    /// Generics: `<A, n: Nat>`, or nothing. Returns each name, its kind (`Type` for a type
    /// parameter, `Nat` for a length) and its position.
    fn generics(&mut self) -> Result<Vec<(String, Sexp, usize)>, Error> {
        if !matches!(self.peek(), Tok::Sym("<" | "<u" | "<s")) {
            return Ok(Vec::new());
        }
        self.open_angle()?;
        let mut out = Vec::new();
        loop {
            let pos = self.pos();
            let Sexp::Atom(n, _) = self.name()? else { unreachable!("name() gives an atom") };
            // `<A>` is a type parameter, `(? A Type)`; `<n: Nat>` is a length.
            let kind = if self.eat_sym(":") { self.ty()? } else { atom("Type", pos) };
            out.push((n, kind, pos));
            if !self.eat_sym(",") || matches!(self.peek(), Tok::Sym(">" | ">>")) {
                break;
            }
        }
        self.close_angle()?;
        Ok(out)
    }

    /// Param: `x: T` becomes `(x T)`, and `shared x: T` becomes `(ω x T)`.
    fn param(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        let quantity = self.quantity();
        let name = self.name()?;
        if !self.is_sym(":") {
            return self.error(self.pos(), format!("expected `:` and the parameter's type, found {}", self.found()));
        }
        self.bump();
        let t = self.ty()?;
        let mut items = Vec::new();
        if let Some(q) = quantity {
            items.push(atom(q, pos));
        }
        items.push(name);
        items.push(t);
        Ok(Sexp::List(items, pos))
    }

    /// IEnum: `enum Shape { Circle(Nat), Empty }` becomes `(data Shape (Circle Nat) (Empty))`.
    fn enum_item(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // `enum`
        let name = self.name()?;
        // `enum List<A>` is `(data (List A) …)`. An enum's parameters are types.
        let generics = self.generics()?;
        let mut header = vec![name.clone()];
        for (n, kind, gpos) in generics {
            if !matches!(&kind, Sexp::Atom(k, _) if k == "Type") {
                return self.error(gpos, format!("an enum's parameters are types, written `<{n}>`; lengths come later"));
            }
            header.push(atom(&n, gpos));
        }
        let header = if header.len() == 1 { name } else { Sexp::List(header, pos) };
        self.expect_sym("{")?;
        let variants = self.comma_list("}", Self::variant)?;
        if variants.is_empty() {
            return self.error(pos, "an enum needs at least one variant");
        }
        let mut items = vec![atom("data", pos), header];
        items.extend(variants);
        Ok(Sexp::List(items, pos))
    }

    /// IStruct: `struct Person { name: String, age: Nat }` becomes
    /// `(struct Person (name String) (age Nat))`, and `struct Pair<A, B> { … }` has the header
    /// `(Pair A B)`, as an enum's does (work/struct.md §2c).
    fn struct_item(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // `struct`
        let name = self.name()?;
        let generics = self.generics()?;
        let mut header = vec![name.clone()];
        for (n, kind, gpos) in generics {
            if !matches!(&kind, Sexp::Atom(k, _) if k == "Type") {
                return self.error(gpos, format!("a struct's parameters are types, written `<{n}>`; lengths come later"));
            }
            header.push(atom(&n, gpos));
        }
        let header = if header.len() == 1 { name } else { Sexp::List(header, pos) };
        if self.is_sym("(") {
            return self.error(self.pos(), "a struct's fields have names: `struct Point { x: Nat, y: Nat }`; for fields by position, write an enum with one variant");
        }
        self.expect_sym("{")?;
        let fields = self.comma_list("}", Self::struct_field)?;
        if fields.is_empty() {
            return self.error(pos, "a struct needs at least one field");
        }
        let mut items = vec![atom("struct", pos), header];
        items.extend(fields);
        Ok(Sexp::List(items, pos))
    }

    /// Field: `age: Nat` becomes `(age Nat)`.
    fn struct_field(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        let name = self.name()?;
        self.expect_sym(":")?;
        let ty = self.ty()?;
        Ok(Sexp::List(vec![name, ty], pos))
    }

    /// Variant: `Empty` becomes `(Empty)`, and `Rect(Nat, Nat)` becomes `(Rect Nat Nat)`.
    fn variant(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        let name = self.name()?;
        let mut items = vec![name];
        if self.eat_sym("(") {
            let fields = self.comma_list(")", Self::ty)?;
            if fields.is_empty() {
                return self.error(pos, "a variant with no fields is written without `()`");
            }
            items.extend(fields);
        }
        Ok(Sexp::List(items, pos))
    }

    // ---------------------------------------------------------------------------------------------
    // Expressions

    /// Expr: a closure, or a pipe chain.
    fn expr(&mut self) -> Result<Sexp, Error> {
        deep(|| self.expr_node())
    }

    fn expr_node(&mut self) -> Result<Sexp, Error> {
        if self.is_sym("|") {
            return self.closure();
        }
        if self.is_sym("||") {
            return self.error(self.pos(), "a closure takes at least one parameter: `|x| e`");
        }
        self.pipe()
    }

    /// EClosure: `|x, y: Nat| e` becomes `(fn x (fn (y Nat) e))`.
    fn closure(&mut self) -> Result<Sexp, Error> {
        let pos = self.expect_sym("|")?;
        let mut binders = Vec::new();
        loop {
            binders.push(self.binder()?);
            if !self.eat_sym(",") || self.is_sym("|") {
                break;
            }
        }
        self.expect_sym("|")?;
        let mut body = self.expr()?;
        for (b, bpos) in binders.into_iter().rev() {
            body = Sexp::List(vec![atom("fn", pos), b, body], bpos);
        }
        Ok(body)
    }

    /// Binder: `x` or `x: T`.
    fn binder(&mut self) -> Result<(Sexp, usize), Error> {
        let pos = self.pos();
        let name = match self.peek() {
            Tok::Kw("_") => {
                self.bump();
                atom("_", pos)
            }
            _ => self.name()?,
        };
        if self.eat_sym(":") {
            let t = self.ty()?;
            return Ok((Sexp::List(vec![name, t], pos), pos));
        }
        Ok((name, pos))
    }

    /// EPipe: `xs |> f(a)` becomes `(f a xs)`, and `xs |> f` becomes `(f xs)`.
    fn pipe(&mut self) -> Result<Sexp, Error> {
        let mut left = self.binary(1)?;
        while self.is_sym("|>") {
            self.bump();
            let (right, shape) = self.postfix()?;
            if let Tok::Sym(s) = self.peek() && binary_op(s).is_some() {
                return self.error(self.pos(), "after `|>` comes a function or a call; put an operator expression in parentheses");
            }
            left = match (shape, right) {
                (Shape::Call, Sexp::List(mut items, pos)) => {
                    items.push(left);
                    Sexp::List(items, pos)
                }
                (_, right) => {
                    let pos = right.pos();
                    Sexp::List(vec![right, left], pos)
                }
            };
        }
        Ok(left)
    }

    /// Expr2 to Expr10 by precedence climbing: parse an operand, then, while the next operator
    /// binds at least as tightly as `min`, take it and parse its right side one level tighter.
    /// One level tighter is what makes `a - b - c` mean `(a - b) - c`.
    fn binary(&mut self, min: u8) -> Result<Sexp, Error> {
        let mut left = self.unary()?;
        while let Tok::Sym(sym) = self.peek()
            && let Some((level, word)) = binary_op(sym)
            && level >= min
        {
            let op_pos = self.pos();
            self.bump();
            let right = self.binary(level + 1)?;
            let pos = left.pos();
            left = Sexp::List(vec![atom(word, op_pos), left, right], pos);
            if level == COMPARISON
                && let Tok::Sym(next) = self.peek()
                && binary_op(next).is_some_and(|(l, _)| l == COMPARISON)
            {
                return self.error(self.pos(), "comparisons don't chain: write `a < b && b < c`");
            }
        }
        Ok(left)
    }

    /// ENot: `!e` becomes `(not e)`.
    fn unary(&mut self) -> Result<Sexp, Error> {
        deep(|| {
            if self.is_sym("!") {
                let pos = self.pos();
                self.bump();
                let e = self.unary()?;
                return Ok(Sexp::List(vec![atom("not", pos), e], pos));
            }
            Ok(self.postfix()?.0)
        })
    }

    /// ECall: `f(x, y)` becomes `(f x y)`, and `f()` becomes `(f)`. Application is curried in the
    /// core, so `f(x)(y)` is `(f x y)` too.
    fn postfix(&mut self) -> Result<(Sexp, Shape), Error> {
        let mut e = self.primary()?;
        let mut shape = Shape::Other;
        while self.is_sym("(") {
            let call_pos = self.pos();
            self.bump();
            let args = self.comma_list(")", Self::expr)?;
            e = match (shape, e) {
                (Shape::Call, Sexp::List(mut items, pos)) => {
                    if args.is_empty() {
                        return self.error(call_pos, "a call with no arguments can only name a definition: `f()`");
                    }
                    items.extend(args);
                    Sexp::List(items, pos)
                }
                (_, f) => {
                    if args.is_empty() && !matches!(f, Sexp::Atom(..)) {
                        return self.error(call_pos, "a call with no arguments can only name a definition: `f()`");
                    }
                    let pos = f.pos();
                    let mut items = vec![f];
                    items.extend(args);
                    Sexp::List(items, pos)
                }
            };
            shape = Shape::Call;
        }
        Ok((e, shape))
    }

    /// Items separated by commas up to `close`, which is consumed. A trailing comma is allowed.
    /// `item` is a method, passed as `Self::expr`: Rust lets a method be named like a function
    /// whose first argument is `&mut self`.
    fn comma_list<T>(&mut self, close: &str, item: fn(&mut Self) -> Result<T, Error>) -> Result<Vec<T>, Error> {
        let mut items = Vec::new();
        while !self.is_sym(close) {
            items.push(item(self)?);
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym(close)?;
        Ok(items)
    }

    /// Expr13.
    fn primary(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Name(n) if self.enums.struct_fields(&n).is_some() => self.struct_literal(&n),
            Tok::Name(n) => {
                self.bump();
                if self.is_sym("!") && self.toks[self.at + 1].tok != Tok::Sym("=") {
                    let hint = if n == "vec" { "; a vector is written `[a, b, c]`" } else { "" };
                    return self.error(pos, format!("Weft has no macros (`{n}!`){hint}"));
                }
                if let Some(hint) = rust_expr(&n, self.peek()) {
                    return self.error(pos, hint);
                }
                if self.is_sym("::") {
                    return self.error(
                        self.pos(),
                        "giving an implicit argument by name (`f::<n = 3>`) isn't supported yet; the checker finds implicits from the other arguments",
                    );
                }
                Ok(atom(&n, pos))
            }
            Tok::Int(n) | Tok::Word(n) => {
                self.bump();
                Ok(atom(&n, pos))
            }
            Tok::Sym("-") => {
                self.bump();
                match self.peek().clone() {
                    Tok::Word(w) => {
                        self.bump();
                        Ok(atom(&format!("-{w}"), pos))
                    }
                    _ => self.error(pos, "only a `W32` literal can be negative, such as `-3w`; `Nat` has no negatives"),
                }
            }
            Tok::Str(s) => {
                self.bump();
                Ok(Sexp::Str(s, pos))
            }
            Tok::Kw(k @ ("true" | "false")) => {
                self.bump();
                Ok(atom(k, pos))
            }
            Tok::Sym("(") => self.paren(),
            Tok::Sym("[") => {
                self.bump();
                let items = self.comma_list("]", Self::expr)?;
                if items.is_empty() {
                    return self.error(pos, "a vector has at least one value");
                }
                let mut v = vec![atom("vec", pos)];
                v.extend(items);
                Ok(Sexp::List(v, pos))
            }
            Tok::Sym("{") => self.block(),
            Tok::Kw("if") => self.if_expr(),
            Tok::Kw("match") => self.match_expr(),
            Tok::Sym("|") => self.error(pos, "put a closure in parentheses here: `(|x| e)`"),
            Tok::Sym("&") => self.error(pos, "Weft has no references: a value is moved, or marked `shared` to use it more than once"),
            Tok::Kw("_") => self.error(pos, "`_` can't be used as a value"),
            _ => self.error(pos, format!("expected an expression, found {}", self.found())),
        }
    }

    /// EStruct: `Person { age: 36, name }` becomes `(Person.mk name 36)`, the fields in the order
    /// the struct declares them. Every field is given once (work/struct.md §2).
    fn struct_literal(&mut self, name: &str) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // the struct's name
        let fields = self.enums.struct_fields(name).expect("called on a struct").to_vec();
        if !self.is_sym("{") {
            let example = fields.iter().map(|f| format!("{f}: …")).collect::<Vec<_>>().join(", ");
            return self.error(pos, format!("`{name}` is a struct: build one with `{name} {{ {example} }}`"));
        }
        self.bump(); // `{`
        let mut given: Vec<(String, Sexp, usize)> = Vec::new();
        while !self.is_sym("}") {
            let fpos = self.pos();
            if self.is_sym("..") {
                return self.error(fpos, "`..` fills in fields only in a pattern; give every field here");
            }
            let field = atom_text(&self.name()?).to_string();
            let value = if self.eat_sym(":") { self.expr()? } else { atom(&field, fpos) };
            if !fields.contains(&field) {
                return self.error(fpos, format!("`{name}` has no field `{field}`; its fields are {}", list(&fields)));
            }
            if given.iter().any(|(f, ..)| *f == field) {
                return self.error(fpos, format!("field `{field}` is given twice"));
            }
            given.push((field, value, fpos));
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym("}")?;
        let mut items = vec![atom(&struct_ctor(name), pos)];
        for f in &fields {
            match given.iter().position(|(g, ..)| g == f) {
                Some(i) => items.push(given.swap_remove(i).1),
                None => return self.error(pos, format!("`{name}` needs field `{f}`")),
            }
        }
        Ok(Sexp::List(items, pos))
    }

    /// `(e)`, or ETuple: `(a, b, c)` becomes `(pair a (pair b c))`.
    fn paren(&mut self) -> Result<Sexp, Error> {
        let pos = self.expect_sym("(")?;
        if self.is_sym(")") {
            return self.error(pos, "`()` isn't a value in Weft");
        }
        let first = self.expr()?;
        if self.eat_sym(")") {
            return Ok(first);
        }
        self.expect_sym(",")?;
        let mut items = vec![first];
        items.extend(self.comma_list(")", Self::expr)?);
        if items.len() == 1 {
            return self.error(pos, "a tuple has at least two values");
        }
        Ok(right_nested(items, "pair", pos))
    }

    /// Block: `{ let x = e1; let (a, b) = e2; e }` becomes `(let (x e1) (let ((a b) e2) e))`.
    fn block(&mut self) -> Result<Sexp, Error> {
        self.expect_sym("{")?;
        let mut lets = Vec::new();
        while self.is_kw("let") {
            let pos = self.pos();
            self.bump();
            let quantity = self.quantity();
            if matches!(self.peek(), Tok::Name(m) if m == "mut") {
                return self.error(self.pos(), "values never change in place, so there is no `mut`: bind the new value with another `let`");
            }
            let pattern = self.pattern()?;
            self.expect_sym("=")?;
            let value = self.expr()?;
            if !self.eat_sym(";") {
                return self.error(self.pos(), format!("expected `;` after the `let`, found {}", self.found()));
            }
            lets.push((pos, quantity, pattern, value));
        }
        if self.is_sym("}") {
            return self.error(self.pos(), "a block ends with its value, after the `let`s");
        }
        let mut body = self.expr()?;
        if self.is_sym(";") {
            return self.error(
                self.pos(),
                "a block holds `let`s and then one value; `e;` would drop the value of `e`",
            );
        }
        self.expect_sym("}")?;
        for (pos, quantity, pattern, value) in lets.into_iter().rev() {
            body = self.let_bind(pos, quantity, pattern, value, body)?;
        }
        Ok(body)
    }

    /// `let p = value; body` in the core. The core's `let` binds a name or a pair of names, so a
    /// nested pair `let (a, (b, c)) = e;` becomes `(let ((a t) e) (let ((b c) t) body))`, with a
    /// new name t. Constructors can fail to match, so they need a `match`.
    fn let_bind(&mut self, pos: usize, quantity: Option<&str>, pattern: Pat, value: Sexp, body: Sexp) -> Result<Sexp, Error> {
        let (binder, inner) = match pattern {
            Pat::Wild(p) => (atom("_", p), Vec::new()),
            Pat::Name(n, p) => (atom(&n, p), Vec::new()),
            Pat::Pair(a, b, p) => {
                let mut inner = Vec::new();
                let mut side = |pat: Pat, this: &mut Self| match pat {
                    Pat::Wild(q) => Ok(atom("_", q)),
                    Pat::Name(n, q) => Ok(atom(&n, q)),
                    Pat::Pair(_, _, q) | Pat::Ctor(_, _, q) => {
                        let t = format!("{}p{}", this.stem, this.next);
                        this.next += 1;
                        inner.push((t.clone(), pat));
                        Ok(atom(&t, q))
                    }
                    other => this.error(other.pos(), "use `match` to test a number"),
                };
                let names = vec![side(*a, self)?, side(*b, self)?];
                (Sexp::List(names, p), inner)
            }
            Pat::Ctor(ref c, _, cpos) => return self.let_ctor(pos, quantity, c.clone(), cpos, pattern, value, body),
            other => return self.error(other.pos(), "use `match` to test a number"),
        };
        let mut body = body;
        for (t, pat) in inner.into_iter().rev() {
            body = self.let_bind(pos, None, pat, atom(&t, pos), body)?;
        }
        let bpos = binder.pos();
        let mut binding = Vec::new();
        if let Some(q) = quantity {
            binding.push(atom(q, pos));
        }
        binding.push(binder);
        binding.push(value);
        Ok(Sexp::List(vec![atom("let", pos), Sexp::List(binding, bpos), body], pos))
    }

    /// `let P(a, b) = p;` or `let Person { name, .. } = p;`: a constructor of an enum with one
    /// variant can't fail to match, so the `let` is a `match` with one arm (work/struct.md §4).
    #[allow(clippy::too_many_arguments)]
    fn let_ctor(&mut self, pos: usize, quantity: Option<&str>, ctor: String, cpos: usize, pattern: Pat, value: Sexp, body: Sexp) -> Result<Sexp, Error> {
        if quantity.is_some() {
            return self.error(pos, "a quantity goes on a name, not on a pattern that takes a value apart");
        }
        if self.enums.variant_count(&ctor) != Some(1) {
            let shown = self.enums.shown(&ctor);
            return self.error(cpos, format!("`{shown}` is one of several variants, so a `let` could fail: use `match`"));
        }
        let arms = vec![Arm { pat: pattern, body, pos }];
        if is_flat(&arms) {
            let arm = &arms[0];
            return Ok(Sexp::List(vec![atom("match", pos), value, Sexp::List(vec![flat_pattern(&arm.pat), arm.body.clone()], pos)], pos));
        }
        let mut compiler = Compiler { src: self.src, enums: &self.enums, stem: &self.stem, next: &mut self.next };
        compiler.compile(value, arms, pos)
    }

    /// Quantity: `shared` is ω, `once` is 1, `erased` is 0, spelled as the core programs spell them.
    fn quantity(&mut self) -> Option<&'static str> {
        let q = match self.peek() {
            Tok::Kw("shared") => "ω",
            Tok::Kw("once") => "1",
            Tok::Kw("erased") => "0",
            _ => return None,
        };
        self.bump();
        Some(q)
    }

    /// If: `if c { a } else if d { b } else { e }` becomes `(if c a (if d b e))`.
    fn if_expr(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // `if`
        let cond = self.expr()?;
        if !self.is_sym("{") {
            return self.error(self.pos(), format!("expected `{{` after the condition, found {}", self.found()));
        }
        let then = self.block()?;
        if !self.is_kw("else") {
            return self.error(self.pos(), "an `if` needs an `else`: it is an expression, and both branches give its value");
        }
        self.bump();
        let other = if self.is_kw("if") { self.if_expr()? } else { self.block()? };
        Ok(Sexp::List(vec![atom("if", pos), cond, then, other], pos))
    }

    /// EMatch: `match xs { Nil => a, Cons(x, r) => b }` becomes `(match xs ((Nil) a) ((Cons x r) b))`.
    fn match_expr(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        self.bump(); // `match`
        let scrutinee = self.expr()?;
        self.expect_sym("{")?;
        let mut arms = Vec::new();
        while !self.is_sym("}") {
            let arm_pos = self.pos();
            let pat = self.pattern()?;
            self.expect_sym("=>")?;
            let starts_block = matches!(self.peek(), Tok::Sym("{") | Tok::Kw("if") | Tok::Kw("match"));
            let body = self.expr()?;
            arms.push(Arm { pat, body, pos: arm_pos });
            let ended_with_brace = self.at > 0 && self.toks[self.at - 1].tok == Tok::Sym("}");
            if self.eat_sym(",") || self.is_sym("}") {
                continue;
            }
            // Rust's rule (grammar note 3): an arm whose body is a block needs no comma.
            if starts_block && ended_with_brace {
                continue;
            }
            return self.error(self.pos(), format!("expected `,` between match arms, found {}", self.found()));
        }
        self.bump(); // `}`
        if arms.is_empty() {
            return self.error(pos, "a `match` needs at least one arm");
        }
        if is_flat(&arms) {
            let mut items = vec![atom("match", pos), scrutinee];
            for arm in arms {
                items.push(Sexp::List(vec![flat_pattern(&arm.pat), arm.body], arm.pos));
            }
            return Ok(Sexp::List(items, pos));
        }
        let mut compiler = Compiler { src: self.src, enums: &self.enums, stem: &self.stem, next: &mut self.next };
        compiler.compile(scrutinee, arms, pos)
    }

    /// Pattern: `_`, `x`, `3`, `Nil`, `Cons(x, Cons(y, _))` or `(a, (b, c))`, nested freely.
    fn pattern(&mut self) -> Result<Pat, Error> {
        deep(|| self.pattern_node())
    }

    fn pattern_node(&mut self) -> Result<Pat, Error> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Kw("_") => {
                self.bump();
                Ok(Pat::Wild(pos))
            }
            Tok::Int(n) => {
                self.bump();
                Ok(Pat::Num(n, pos))
            }
            Tok::Name(n) if self.enums.struct_fields(&n).is_some() => self.struct_pattern(&n),
            Tok::Name(n) => {
                self.bump();
                let has_fields = self.eat_sym("(");
                if !has_fields && !self.enums.is_ctor(&n) {
                    return Ok(Pat::Name(n, pos));
                }
                let fields = if has_fields { self.comma_list(")", Self::pattern)? } else { Vec::new() };
                if has_fields && fields.is_empty() {
                    return self.error(pos, format!("a constructor with no fields is written `{n}`, without `()`"));
                }
                check_ctor(&self.enums, self.src, &n, fields.len(), pos)?;
                Ok(Pat::Ctor(n, fields, pos))
            }
            Tok::Sym("(") => {
                self.bump();
                let items = self.comma_list(")", Self::pattern)?;
                if items.len() < 2 {
                    return self.error(pos, "a tuple pattern has at least two parts");
                }
                // `(a, b, c)` is `(a, (b, c))`, as tuples are nested pairs.
                let mut items = items;
                let mut acc = items.pop().expect("at least two");
                while let Some(item) = items.pop() {
                    let ipos = item.pos();
                    acc = Pat::Pair(Box::new(item), Box::new(acc), ipos);
                }
                Ok(acc)
            }
            _ => self.error(pos, format!("expected a pattern, found {}", self.found())),
        }
    }

    /// PStruct: `Person { name, age: a, .. }`, as the pattern `Person.mk(name, a)` with `_` for
    /// each field `..` drops. Without `..`, every field is named.
    fn struct_pattern(&mut self, name: &str) -> Result<Pat, Error> {
        let pos = self.pos();
        self.bump(); // the struct's name
        let fields = self.enums.struct_fields(name).expect("called on a struct").to_vec();
        if !self.is_sym("{") {
            return self.error(pos, format!("`{name}` is a struct: take it apart with `{name} {{ {}, .. }}`", fields[0]));
        }
        self.bump(); // `{`
        let mut given: Vec<(String, Pat)> = Vec::new();
        let mut rest = false;
        while !self.is_sym("}") {
            let fpos = self.pos();
            if self.eat_sym("..") {
                rest = true;
                if !self.is_sym("}") {
                    return self.error(fpos, "`..` comes last in a struct pattern");
                }
                break;
            }
            let field = atom_text(&self.name()?).to_string();
            let pat = if self.eat_sym(":") { self.pattern()? } else { Pat::Name(field.clone(), fpos) };
            if !fields.contains(&field) {
                return self.error(fpos, format!("`{name}` has no field `{field}`; its fields are {}", list(&fields)));
            }
            if given.iter().any(|(f, _)| *f == field) {
                return self.error(fpos, format!("field `{field}` is named twice"));
            }
            given.push((field, pat));
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym("}")?;
        let mut pats = Vec::new();
        for f in &fields {
            match given.iter().position(|(g, _)| g == f) {
                Some(i) => pats.push(given.swap_remove(i).1),
                None if rest => pats.push(Pat::Wild(pos)),
                None => return self.error(pos, format!("this pattern doesn't name field `{f}`; write `..` to skip the fields it doesn't name")),
            }
        }
        Ok(Pat::Ctor(struct_ctor(name), pats, pos))
    }

    // ---------------------------------------------------------------------------------------------
    // Types

    /// Type: `A -> B -> C` becomes `(-> A (-> B C))`.
    fn ty(&mut self) -> Result<Sexp, Error> {
        deep(|| {
            let left = self.ty_sum()?;
            if self.is_sym("->") {
                let pos = self.pos();
                self.bump();
                let right = self.ty()?;
                let lpos = left.pos();
                return Ok(Sexp::List(vec![atom("->", pos), left, right], lpos));
            }
            Ok(left)
        })
    }

    /// Type1: `n + 1` becomes `(+ n 1)`, for lengths.
    fn ty_sum(&mut self) -> Result<Sexp, Error> {
        let mut left = self.ty_atom()?;
        while self.is_sym("+") {
            let pos = self.pos();
            self.bump();
            let right = self.ty_atom()?;
            let lpos = left.pos();
            left = Sexp::List(vec![atom("+", pos), left, right], lpos);
        }
        Ok(left)
    }

    /// Type2: a name, a number, `Name<…>` or a tuple type. `Vec<T, n>` becomes `(Vec n T)`: the
    /// core puts the length first.
    fn ty_atom(&mut self) -> Result<Sexp, Error> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Name(n) => {
                self.bump();
                if !matches!(self.peek(), Tok::Sym("<" | "<u" | "<s")) {
                    return Ok(atom(&n, pos));
                }
                self.open_angle()?;
                let mut args = Vec::new();
                loop {
                    args.push(self.ty()?);
                    if !self.eat_sym(",") || matches!(self.peek(), Tok::Sym(">" | ">>")) {
                        break;
                    }
                }
                self.close_angle()?;
                if n == "Vec" {
                    let [elem, len]: [Sexp; 2] = args.try_into().or_else(|_| {
                        self.error(pos, "`Vec` takes a type and a length: `Vec<Nat, 3>`")
                    })?;
                    return Ok(Sexp::List(vec![atom("Vec", pos), len, elem], pos));
                }
                let mut items = vec![atom(&n, pos)];
                items.extend(args);
                Ok(Sexp::List(items, pos))
            }
            Tok::Int(n) => {
                self.bump();
                Ok(atom(&n, pos))
            }
            Tok::Sym("(") => {
                self.bump();
                let items = self.comma_list(")", Self::ty)?;
                match items.len() {
                    0 => self.error(pos, "`()` isn't a type in Weft"),
                    1 => Ok(items.into_iter().next().unwrap()),
                    _ => Ok(right_nested(items, "Pair", pos)),
                }
            }
            Tok::Kw("fn") => self.error(pos, "a function type is written `A -> B`, as in `Nat -> Nat`"),
            Tok::Sym("&") => self.error(pos, "Weft has no references: write the type itself"),
            _ => self.error(pos, format!("expected a type, found {}", self.found())),
        }
    }
}

/// A hint for a Rust item keyword at the top level, which Weft doesn't have.
fn rust_item(word: &str) -> Option<String> {
    Some(match word {
        "impl" | "trait" => format!("Weft has no `{word}`: write functions that take the value as a parameter"),
        "use" | "mod" | "pub" => format!("Weft has no modules yet, so no `{word}`: every program is one file"),
        "let" | "const" | "static" => "a top-level value is a function with no parameters: `fn name() -> T { … }`".to_string(),
        _ => return None,
    })
}

/// A hint for a Rust statement keyword used as an expression, which Weft doesn't have. A word is
/// only taken for the keyword when what follows can't be a call, so a function named `loop`
/// still works.
fn rust_expr(word: &str, next: &Tok) -> Option<&'static str> {
    if matches!(next, Tok::Sym("(" | "," | ")" | ";" | "}" | "]")) || binary_op_tok(next) {
        return None;
    }
    Some(match word {
        "return" => "Weft has no `return`: a block's value is its last expression",
        "while" | "for" | "loop" => "Weft has no loops: write a function that calls itself",
        _ => return None,
    })
}

// `a`, `b` and `c`, for an error that lists names.
fn list(names: &[String]) -> String {
    let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    match names.as_slice() {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

fn binary_op_tok(t: &Tok) -> bool {
    matches!(t, Tok::Sym(s) if binary_op(s).is_some() || *s == "|>")
}

/// Collects the names used as types in a core type: every atom except the heads of `(Vec n T)`,
/// `(-> A B)`, `(Pair A B)` and `(List A)`, and except lengths.
fn type_names(t: &Sexp, out: &mut Vec<Sexp>) {
    deep(|| match t {
        Sexp::Atom(..) => out.push(t.clone()),
        Sexp::List(items, _) => match items.as_slice() {
            [Sexp::Atom(h, _), _, elem] if h == "Vec" => type_names(elem, out),
            [Sexp::Atom(h, _), ..] if h == "+" => {}
            [_, args @ ..] => args.iter().for_each(|a| type_names(a, out)),
            [] => {}
        },
        Sexp::Str(..) => {}
    })
}

/// Collects the names used as lengths in a core type: the length of every `(Vec n T)`, which may be
/// a sum `(+ n 1)`. Numbers are skipped.
fn length_names(t: &Sexp, out: &mut Vec<Sexp>) {
    deep(|| {
        let Sexp::List(items, _) = t else { return };
        if let [Sexp::Atom(head, _), len, elem] = items.as_slice()
            && head == "Vec"
        {
            length_atoms(len, out);
            length_names(elem, out);
            return;
        }
        for item in items {
            length_names(item, out);
        }
    })
}

fn length_atoms(len: &Sexp, out: &mut Vec<Sexp>) {
    match len {
        Sexp::Atom(n, _) if !n.starts_with(|c: char| c.is_ascii_digit()) => out.push(len.clone()),
        Sexp::List(items, _) => items.iter().skip(1).for_each(|i| length_atoms(i, out)),
        _ => {}
    }
}

fn atom_text(s: &Sexp) -> &str {
    match s {
        Sexp::Atom(t, _) => t,
        _ => "f",
    }
}

/// `[a, b, c]` as `(head a (head b c))`: tuples are nested pairs.
fn right_nested(mut items: Vec<Sexp>, head: &str, pos: usize) -> Sexp {
    let mut acc = items.pop().expect("at least two items");
    while let Some(item) = items.pop() {
        let ipos = item.pos();
        acc = Sexp::List(vec![atom(head, pos), item, acc], ipos);
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    // Parses and prints the core text, which ignores positions.
    const LIST: &str = "enum List { Nil, Cons(Nat, List) }";

    fn core(src: &str) -> String {
        parse_expr(src, LIST).unwrap_or_else(|e| panic!("{src}: {e}")).to_string()
    }

    fn err(src: &str) -> String {
        parse_expr(src, LIST).unwrap_err().0
    }

    #[test]
    fn precedence_and_associativity() {
        assert_eq!(core("a + b * c"), "(+ a (* b c))");
        assert_eq!(core("a - b - c"), "(- (- a b) c)");
        assert_eq!(core("a < b + 1 && !p || q"), "(or (and (< a (+ b 1)) (not p)) q)");
        // Rust's order, not C's: bit operators bind tighter than comparisons.
        assert_eq!(core("x & 1 == 0"), "(== (& x 1) 0)");
        assert_eq!(core("a << 2 | b ^ c"), "(| (<< a 2) (^ b c))");
        assert_eq!(core("(a + b) * c"), "(* (+ a b) c)");
    }

    #[test]
    fn word_operators_and_literals() {
        assert_eq!(core("a -s 1w"), "(-s a 1w)");
        assert_eq!(core("x <=u -3w"), "(<=u x -3w)");
        assert_eq!(core("x - s"), "(- x s)");
        assert_eq!(core("\"hi\""), "\"hi\"");
    }

    #[test]
    fn calls_tuples_vectors() {
        assert_eq!(core("f(x, y + 1)"), "(f x (+ y 1))");
        assert_eq!(core("f(x)(y)"), "(f x y)");
        assert_eq!(core("main()"), "(main)");
        assert_eq!(core("(a, b, c)"), "(pair a (pair b c))");
        assert_eq!(core("[3, 1, 2,]"), "(vec 3 1 2)");
        assert_eq!(core("sort([3, 1, 2])"), "(sort (vec 3 1 2))");
    }

    #[test]
    fn pipes_and_closures() {
        assert_eq!(core("xs |> map(f) |> sum"), "(sum (map f xs))");
        assert_eq!(core("a + b |> f"), "(f (+ a b))");
        assert_eq!(core("|x| x + 1"), "(fn x (+ x 1))");
        assert_eq!(core("|x: Nat, y| x * y"), "(fn (x Nat) (fn y (* x y)))");
        assert_eq!(core("apply(|n| n + 1, 5)"), "(apply (fn n (+ n 1)) 5)");
    }

    #[test]
    fn blocks_and_if() {
        assert_eq!(core("{ let x = 1; let (a, b) = p; x + a }"), "(let (x 1) (let ((a b) p) (+ x a)))");
        assert_eq!(core("{ let shared a = array(4, 3); let once k = 2; k }"), "(let (ω a (array 4 3)) (let (1 k 2) k))");
        assert_eq!(core("if c { 1 } else if d { 2 } else { 3 }"), "(if c 1 (if d 2 3))");
    }

    #[test]
    fn matches() {
        assert_eq!(
            core("match xs { Nil => 0, Cons(x, rest) => x + sum(rest), }"),
            "(match xs ((Nil) 0) ((Cons x rest) (+ x (sum rest))))"
        );
        // A block-bodied arm needs no comma; a match on a number binds the last arm's name.
        assert_eq!(core("match n { 0 => { a } m => m }"), "(match n (0 a) (m m))");
        assert_eq!(core("match p { Cons(_, r) => r, Nil => p }"), "(match p ((Cons _ r) r) ((Nil) p))");
    }

    #[test]
    fn types() {
        let t = |s| parse_type(s).unwrap().to_string();
        assert_eq!(t("Vec<Nat, n + 1>"), "(Vec (+ n 1) Nat)");
        assert_eq!(t("Vec<Vec<Nat, 2>, 3>"), "(Vec 3 (Vec 2 Nat))");
        assert_eq!(t("(Nat, Bool) -> Vec<s, 2>"), "(-> (Pair Nat Bool) (Vec 2 s))");
        assert_eq!(parse_type("Vec<Vec<Nat, n>>").unwrap_err().0, "1:1: `Vec` takes a type and a length: `Vec<Nat, 3>`");
    }

    #[test]
    fn helpful_errors() {
        assert_eq!(err("a < b < c"), "1:7: comparisons don't chain: write `a < b && b < c`");
        assert_eq!(err("{ let x = 1; x; }"), "1:15: a block holds `let`s and then one value; `e;` would drop the value of `e`");
        assert_eq!(err("if c { 1 }"), "1:11: an `if` needs an `else`: it is an expression, and both branches give its value");
        assert_eq!(err("-3"), "1:1: only a `W32` literal can be negative, such as `-3w`; `Nat` has no negatives");
        assert_eq!(err("x |> a + b"), "1:8: after `|>` comes a function or a call; put an operator expression in parentheses");
        assert_eq!(err("f(|x| x) + |y| y"), "1:12: put a closure in parentheses here: `(|x| e)`");
        assert_eq!(err("match xs { Cons(a, Cons(b, c)) => a }"), "1:1: this `match` has no arm for `Nil`");
    }

    #[test]
    fn nested_patterns() {
        // The first column is tested, then the tail: one core match per constructor test.
        assert_eq!(
            core("match xs { Cons(x, Cons(y, r)) => x + y, Cons(x, Nil) => x, Nil => 0 }"),
            "(match xs ((Nil) 0) ((Cons _sp0 _sp1) (match _sp1 ((Nil) (let (x _sp0) x)) ((Cons _sp2 _sp3) (let (x _sp0) (let (y _sp2) (let (r _sp3) (+ x y))))))))"
        );
        // `_` covers the constructors no arm names.
        assert_eq!(core("match xs { Nil => 1, _ => 0 }"), "(match xs ((Nil) 1) ((Cons _sp0 _sp1) 0))");
        // A name for a value already taken apart is bound to it rebuilt, so it is used once.
        assert_eq!(
            core("match xs { Cons(x, Nil) => x, ys => len(ys) }"),
            "(match xs ((Nil) (let (ys Nil) (len ys))) ((Cons _sp0 _sp1) (match _sp1 ((Nil) (let (x _sp0) x)) ((Cons _sp2 _sp3) (let (ys (Cons _sp0 (Cons _sp2 _sp3))) (len ys))))))"
        );
        // A pair in a match, and a scrutinee that isn't a name.
        assert_eq!(core("match f(p) { (a, b) => a + b }"), "(let (_sp0 (f p)) (let ((_sp1 _sp2) _sp0) (let (a _sp1) (let (b _sp2) (+ a b)))))");
    }

    #[test]
    fn nested_pattern_errors() {
        assert_eq!(err("match xs { Cons(x, Cons(y, r)) => x, Nil => 0 }"), "1:1: this `match` has no arm for `Cons(_, Nil)`");
        assert_eq!(err("match xs { _ => 0, Nil => 1 }"), "1:20: this arm is never reached: the arms above it match everything it does");
        assert_eq!(err("match xs { Cons(x) => x, Nil => 0 }"), "1:12: `Cons` has 2 fields, but this pattern gives 1");
        assert_eq!(err("match xs { Cons => 1, Nil => 0 }"), "1:12: `Cons` has 2 fields, but this pattern gives 0");
        assert_eq!(err("match xs { Cons(0, r) => 1, _ => 0 }"), "1:17: a number pattern can only be a whole arm of a match on a number");
    }

    #[test]
    fn rust_habits_get_pointed_errors() {
        assert_eq!(err("vec![1, 2]"), "1:1: Weft has no macros (`vec!`); a vector is written `[a, b, c]`");
        assert_eq!(err("f(&x)"), "1:3: Weft has no references: a value is moved, or marked `shared` to use it more than once");
        assert_eq!(err("{ let mut x = 1; x }"), "1:7: values never change in place, so there is no `mut`: bind the new value with another `let`");
        assert_eq!(err("{ return x }"), "1:3: Weft has no `return`: a block's value is its last expression");
        assert_eq!(err("while x { 1 }"), "1:1: Weft has no loops: write a function that calls itself");
        // A function named like a keyword is still a function.
        assert_eq!(core("loop(3) + 1"), "(+ (loop 3) 1)");
        assert_eq!(core("a != b"), "(!= a b)");
    }

    #[test]
    fn nested_lets() {
        assert_eq!(core("{ let (a, b) = p; a }"), "(let ((a b) p) a)");
        assert_eq!(core("{ let (a, b, c) = p; a + c }"), "(let ((a _sp0) p) (let ((b c) _sp0) (+ a c)))");
        assert_eq!(err("{ let Cons(x, r) = xs; x }"), "1:7: `Cons` is one of several variants, so a `let` could fail: use `match`");
    }

    // work/struct.md: a struct is a data type with one constructor, `Person.mk`.
    #[test]
    fn structs() {
        const P: &str = "struct Person { name: String, age: Nat }\n";
        let fun = |body: &str| program(&format!("{P}fn f(p: Person) -> Nat {{ {body} }}"));
        let def = |body: &str| format!("(struct Person (name String) (age Nat))\n(def (f (p Person)) Nat {body})");
        assert_eq!(program("struct Both<A, B> { first: A, second: B }"), "(struct (Both A B) (first A) (second B))");
        // Construction: any order, with the shorthand; the core has the declared order.
        assert_eq!(fun("let age = 3; g(Person { age, name: \"ada\" })"), def("(let (age 3) (g (Person.mk \"ada\" age)))"));
        // `let` and `match` take fields by name; `..` drops the rest.
        assert_eq!(fun("let Person { name: n, age } = p; age"), def("(match p ((Person.mk n age) age))"));
        assert_eq!(fun("match p { Person { age, .. } => age }"), def("(match p ((Person.mk _ age) age))"));
        // A struct inside a pair, and `let` on an enum with one variant.
        assert_eq!(fun("let (Person { age, .. }, k) = (p, 1); age + k"), def("(let ((_sp0 k) (pair p 1)) (match _sp0 ((Person.mk _ age) (+ age k))))"));
        assert_eq!(program("enum P { Mk(Nat, Nat) }\nfn f(p: P) -> Nat { let Mk(a, b) = p; a + b }"), "(data P (Mk Nat Nat))\n(def (f (p P)) Nat (match p ((Mk a b) (+ a b))))");
    }

    #[test]
    fn struct_errors() {
        let e = |body: &str| {
            let src = format!("struct Person {{ name: String, age: Nat }}\nenum L {{ Nil, Cons(Nat, L) }}\nfn f(p: Person, l: L) -> Nat {{ {body} }}");
            parse(&src).unwrap_err().0
        };
        assert_eq!(e("g(Person { name: \"a\" })"), "3:34: `Person` needs field `age`");
        assert_eq!(e("g(Person { name: \"a\", age: 1, age: 2 })"), "3:62: field `age` is given twice");
        assert_eq!(e("g(Person { nam: \"a\", age: 1 })"), "3:43: `Person` has no field `nam`; its fields are `name` and `age`");
        assert_eq!(e("g(Person { .. })"), "3:43: `..` fills in fields only in a pattern; give every field here");
        assert_eq!(e("g(Person(\"a\", 1))"), "3:34: `Person` is a struct: build one with `Person { name: …, age: … }`");
        assert_eq!(e("let Person { age } = p; age"), "3:36: this pattern doesn't name field `name`; write `..` to skip the fields it doesn't name");
        assert_eq!(e("let Person { .., age } = p; age"), "3:45: `..` comes last in a struct pattern");
        assert_eq!(e("let Cons(x, r) = l; x"), "3:36: `Cons` is one of several variants, so a `let` could fail: use `match`");
        assert_eq!(e("let shared Person { age, .. } = p; age"), "3:32: a quantity goes on a name, not on a pattern that takes a value apart");
        assert_eq!(parse("struct P(Nat)").unwrap_err().0, "1:9: a struct's fields have names: `struct Point { x: Nat, y: Nat }`; for fields by position, write an enum with one variant");
        assert_eq!(parse("struct P {}").unwrap_err().0, "1:1: a struct needs at least one field");
    }

    fn program(src: &str) -> String {
        parse(src).unwrap_or_else(|e| panic!("{e}")).iter().map(|s| s.to_string()).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn declarations() {
        assert_eq!(
            program("fn sum(xs: List) -> Nat { match xs { Nil => 0, Cons(x, r) => x + sum(r) } }\nenum List { Nil, Cons(Nat, List) }"),
            "(def (sum (xs List)) Nat (match xs ((Nil) 0) ((Cons x r) (+ x (sum r)))))\n(data List (Nil) (Cons Nat List))"
        );
        assert_eq!(program("fn main() -> Nat { 1 }"), "(def (main) Nat 1)");
        assert_eq!(
            program("fn both(shared t: Tree, once k: Nat) -> (Tree, Tree) { (t, t) }"),
            "(def (both (ω t Tree) (1 k Nat)) (Pair Tree Tree) (pair t t))"
        );
    }

    #[test]
    fn implicits_declared_and_automatic() {
        assert_eq!(
            program("fn head<n: Nat>(v: Vec<Nat, n + 1>) -> Nat { let (x, r) = v; x }"),
            "(def (head (? n Nat) (v (Vec (+ n 1) Nat))) Nat (let ((x r) v) x))"
        );
        // `n` and `m` are bound for you, in order of first use; `s` is split back out of `<s`.
        assert_eq!(
            program("fn join(a: Vec<Nat, n>, b: Vec<Nat, m>) -> Vec<Nat, n + m> { f(a, b) }"),
            "(def (join (? n Nat) (? m Nat) (a (Vec n Nat)) (b (Vec m Nat))) (Vec (+ n m) Nat) (f a b))"
        );
        assert_eq!(
            program("fn f<s: Nat>(v: Vec<Nat, s>) -> Nat { 0 }"),
            "(def (f (? s Nat) (v (Vec s Nat))) Nat 0)"
        );
    }

    #[test]
    fn type_parameters() {
        assert_eq!(program("fn id<A>(x: A) -> A { x }"), "(def (id (? A Type) (x A)) A x)");
        // A single capital letter is bound for you; an enum's name is not.
        assert_eq!(
            program("enum List<A> { Nil, Cons(A, List<A>) }\nfn map(shared f: A -> B, xs: List<A>) -> List<B> { Nil }"),
            "(data (List A) (Nil) (Cons A (List A)))\n(def (map (? A Type) (? B Type) (ω f (-> A B)) (xs (List A))) (List B) Nil)"
        );
        assert_eq!(program("enum T { K }\nfn f(x: T) -> T { x }"), "(data T (K))\n(def (f (x T)) T x)");
        // Lengths and types together.
        assert_eq!(
            program("fn first(v: Vec<A, n + 1>) -> A { let (x, _) = v; x }"),
            "(def (first (? A Type) (? n Nat) (v (Vec (+ n 1) A))) A (let ((x _) v) x))"
        );
    }

    #[test]
    fn declaration_errors() {
        let e = |s| parse(s).unwrap_err().0;
        assert_eq!(e("fn f(v: Vec<Nat, len>) -> Nat { 0 }"), "1:18: `len` isn't declared: write `fn f<len: Nat>(…)`; only single-letter lengths are declared for you");
        assert_eq!(e("enum Vec2<n: Nat> { V }"), "1:11: an enum's parameters are types, written `<n>`; lengths come later");
        assert_eq!(e("fn f(x: Nat) { x }"), "1:14: expected `->` and the result type, found `{`");
        assert_eq!(e("let x = 1;"), "1:1: expected `fn`, `enum` or `struct`, found `let`");
        assert_eq!(e("fn len(x: Nat) -> Nat { x }"), "1:4: `len` is a built-in operation, so a function can't be named `len`");
        assert_eq!(e("fn f(x: &Nat) -> Nat { x }"), "1:9: Weft has no references: write the type itself");
        assert_eq!(e("fn f(g: fn(Nat) -> Nat) -> Nat { 0 }"), "1:9: a function type is written `A -> B`, as in `Nat -> Nat`");
    }

    #[test]
    fn positions_point_into_the_surface_text() {
        let e = parse_expr("f(x,\n  y + 1)", "").unwrap();
        let Sexp::List(items, 0) = &e else { panic!("{e:?}") };
        assert_eq!(items[2].pos(), 7); // `y + 1` starts at `y`
    }
}
