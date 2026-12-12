//! The reader: source text to S-expressions.
//!
//! An S-expression is an atom, such as `fib`, `10` or `+`, or a list of S-expressions in
//! parentheses. A `;` starts a comment that runs to the end of the line. The reader knows nothing
//! about the language: the next stage decides what each list means.

use std::fmt;

use crate::value::Sexp;

#[derive(Debug, PartialEq)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

// The line and column of a byte offset in src, both counted from 1.
pub fn line_col(src: &str, pos: usize) -> (usize, usize) {
    let before = &src[..pos];
    let line = before.matches('\n').count() + 1;
    let col = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
    (line, col)
}

// Reads every S-expression in src.
pub fn read(src: &str) -> Result<Vec<Sexp>, Error> {
    let mut reader = Reader { src, pos: 0 };
    let mut items = Vec::new();
    loop {
        reader.skip();
        match reader.peek() {
            None => return Ok(items),
            Some(')') => return reader.error(reader.pos, "this `)` has no matching `(`"),
            Some(_) => items.push(reader.sexp()?),
        }
    }
}

struct Reader<'a> {
    src: &'a str,
    pos: usize, // byte offset into src
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    // Skip whitespace and `;` comments.
    fn skip(&mut self) {
        loop {
            let trimmed = self.rest().trim_start();
            self.pos = self.src.len() - trimmed.len();
            if !trimmed.starts_with(';') {
                return;
            }
            self.pos += trimmed.find('\n').unwrap_or(trimmed.len());
        }
    }

    fn error<T>(&self, pos: usize, msg: &str) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    // One S-expression. The caller has skipped whitespace and checked that the next character
    // starts one: it is neither the end of the input nor a `)`.
    // Recursive once per `(`, so it grows the stack through `deep` like every other recursive pass.
    fn sexp(&mut self) -> Result<Sexp, Error> {
        crate::deep(|| self.sexp_node())
    }

    fn sexp_node(&mut self) -> Result<Sexp, Error> {
        let start = self.pos;
        if self.peek() == Some('"') {
            return self.string();
        }
        if self.peek() == Some('(') {
            self.pos += 1;
            let mut items = Vec::new();
            loop {
                self.skip();
                match self.peek() {
                    Some(')') => {
                        self.pos += 1;
                        return Ok(Sexp::List(items, start));
                    }
                    None => return self.error(start, "this `(` is never closed"),
                    Some(_) => items.push(self.sexp()?),
                }
            }
        }
        // An atom runs until whitespace, a parenthesis or a comment.
        let rest = self.rest();
        let len = rest.find(|c: char| c.is_whitespace() || "();".contains(c)).unwrap_or(rest.len());
        self.pos += len;
        Ok(Sexp::Atom(rest[..len].to_string(), start))
    }

    // A double-quoted UTF-8 string. Escapes: \\ \" \n \t \u{hex}. `\u` is one Unicode scalar.
    fn string(&mut self) -> Result<Sexp, Error> {
        let start = self.pos;
        self.pos += 1;
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return self.error(start, "this string is never closed"),
                Some('"') => {
                    self.pos += 1;
                    return Ok(Sexp::Str(out, start));
                }
                Some('\n') => return self.error(self.pos, "a string cannot contain a raw newline"),
                Some('\\') => {
                    self.pos += 1;
                    match self.peek() {
                        Some('\\') => out.push('\\'),
                        Some('"') => out.push('"'),
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            self.pos += 1;
                            if self.peek() != Some('{') {
                                return self.error(self.pos, "expected `{` after `\\u`");
                            }
                            self.pos += 1;
                            let hex_at = self.pos;
                            while self.peek().is_some_and(|c| c.is_ascii_hexdigit()) {
                                self.pos += 1;
                            }
                            let hex = &self.src[hex_at..self.pos];
                            if self.peek() != Some('}') {
                                return self.error(self.pos, "expected `}` to close `\\u{}`");
                            }
                            self.pos += 1;
                            if hex.is_empty() {
                                return self.error(hex_at, "`\\u{}` needs hex digits");
                            }
                            let Ok(code) = u32::from_str_radix(hex, 16) else {
                                return self.error(hex_at, "bad hex in `\\u{}`");
                            };
                            let Some(ch) = char::from_u32(code) else {
                                return self.error(hex_at, "`\\u{}` is not a Unicode scalar");
                            };
                            out.push(ch);
                            continue;
                        }
                        Some(c) => return self.error(self.pos, &format!("unknown string escape `\\{c}`")),
                        None => return self.error(start, "a string escape is cut off"),
                    }
                    self.pos += 1;
                }
                Some(c) => {
                    out.push(c);
                    self.pos += c.len_utf8();
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn show(src: &str) -> String {
        read(src).unwrap().iter().map(|s| s.to_string()).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn reads_atoms_and_nested_lists() {
        let src = "(def (fib (n Nat)) Nat\n  (match n (0 0) (1 1)))  main";
        assert_eq!(show(src), "(def (fib (n Nat)) Nat (match n (0 0) (1 1)))\nmain");
    }

    #[test]
    fn skips_comments() {
        assert_eq!(show("; a comment\n(+ 1 2) ; another\n; last"), "(+ 1 2)");
        assert_eq!(show("(a;comment\nb)"), "(a b)");
    }

    #[test]
    fn reads_empty_input_and_empty_lists() {
        assert_eq!(read("  \n ; nothing\n").unwrap(), vec![]);
        assert_eq!(show("()"), "()");
    }

    #[test]
    fn records_where_each_expression_starts() {
        let items = read("x\n  (f y)").unwrap();
        assert_eq!(items[0].pos(), 0);
        assert_eq!(items[1].pos(), 4);
        let Sexp::List(inner, _) = &items[1] else { panic!("expected a list") };
        assert_eq!(line_col("x\n  (f y)", inner[1].pos()), (2, 6));
    }

    #[test]
    fn reports_unbalanced_parentheses() {
        assert_eq!(read("(f\n  (g x)"), Err(Error("1:1: this `(` is never closed".into())));
        assert_eq!(read("(f x))"), Err(Error("1:6: this `)` has no matching `(`".into())));
    }

    #[test]
    fn fresh_stem_avoids_source_text() {
        assert_eq!(crate::fresh_stem("hello"), "_s");
        assert_eq!(crate::fresh_stem("uses _s already"), "__s");
    }
}
