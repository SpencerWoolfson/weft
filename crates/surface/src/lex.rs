//! The lexer: `.wf` text to tokens (`grammar/Weft.cf`, the tokens and the keywords).
//!
//! Every token keeps the byte offset of its first character, so errors and the S-expressions the
//! parser builds point into the `.wf` text, and `line_col` turns that into a line and column.

use sexp::{Error, Sexp, line_col};

/// One token of the surface syntax.
#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    /// A name: a letter or `_`, then letters, digits or `_`. Not a keyword, and not `_` alone.
    Name(String),
    /// A natural-number literal, kept as written: `42`.
    Int(String),
    /// A `W32` literal, kept as written: `5w`.
    Word(String),
    /// A string literal, already decoded.
    Str(String),
    /// A keyword: `fn`, `let`, `_`, …
    Kw(&'static str),
    /// An operator or punctuation: `+`, `->`, `<=u`, `(`, …
    Sym(&'static str),
    /// The end of the text.
    Eof,
}

/// A token and the byte offset where it starts.
#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub tok: Tok,
    pub pos: usize,
}

const KEYWORDS: [&str; 13] = [
    "fn", "enum", "struct", "let", "match", "if", "else", "true", "false", "shared", "once", "erased", "_",
];

// Longest first, so that `<=u` wins over `<=` and `<=` over `<`.
const SYMBOLS: [&str; 57] = [
    "<=u", "<=s", ">=u", ">=s", ">>u", ">>s", //
    "::", "..", "->", "=>", "|>", "||", "&&", "==", "!=", "<=", ">=", "<<", ">>", //
    "<u", "<s", ">u", ">s", "+u", "+s", "+%", "-u", "-s", "-%", "*u", "*s", "*%", "/u", "/s",
    "%u", "%s", //
    "+", "-", "*", "/", "%", "<", ">", "=", "!", "&", "|", "^", "(", ")", "{", "}", "[", "]",
    ",", ";", ":",
];

fn is_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Splits `src` into tokens, ending with [`Tok::Eof`].
pub fn lex(src: &str) -> Result<Vec<Token>, Error> {
    let mut lexer = Lexer { src, pos: 0 };
    let mut out = Vec::new();
    loop {
        lexer.skip();
        let pos = lexer.pos;
        let Some(c) = lexer.peek() else {
            out.push(Token { tok: Tok::Eof, pos });
            return Ok(out);
        };
        let tok = if is_name_start(c) {
            lexer.name()
        } else if c.is_ascii_digit() {
            lexer.number()?
        } else if c == '"' {
            lexer.string()?
        } else {
            lexer.symbol()?
        };
        out.push(Token { tok, pos });
    }
}

struct Lexer<'a> {
    src: &'a str,
    pos: usize, // byte offset into src
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn error<T>(&self, pos: usize, msg: &str) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    // Skips whitespace and `//` comments.
    fn skip(&mut self) {
        loop {
            let rest = self.rest();
            let trimmed = rest.trim_start();
            self.pos += rest.len() - trimmed.len();
            if !trimmed.starts_with("//") {
                return;
            }
            self.pos += trimmed.find('\n').unwrap_or(trimmed.len());
        }
    }

    // Reads while `keep` holds and returns what it read.
    fn take_while(&mut self, keep: impl Fn(char) -> bool) -> &'a str {
        let rest = self.rest();
        let len = rest.find(|c| !keep(c)).unwrap_or(rest.len());
        self.pos += len;
        &rest[..len]
    }

    fn name(&mut self) -> Tok {
        let word = self.take_while(is_name_char);
        // `iter().find` returns a reference into KEYWORDS, which lives for the whole program, so
        // the `&'static str` can go into the token without copying the word.
        match KEYWORDS.iter().find(|k| **k == word) {
            Some(k) => Tok::Kw(k),
            None => Tok::Name(word.to_string()),
        }
    }

    // `42` or `5w`. A number running into any other letter is an error, as `5x` is in Rust.
    fn number(&mut self) -> Result<Tok, Error> {
        let start = self.pos;
        let digits = self.take_while(|c| c.is_ascii_digit());
        let tail = self.take_while(is_name_char);
        match tail {
            "" => Ok(Tok::Int(digits.to_string())),
            "w" => Ok(Tok::Word(format!("{digits}w"))),
            _ => self.error(start, "a number can't run into a name; a `W32` literal is written `5w`"),
        }
    }

    // A string literal. The S-expression reader already decodes the same escapes (`\n`, `\t`,
    // `\"`, `\\`, `\u{…}`), so this finds where the literal ends and lets the reader decode it:
    // one definition of the escapes for both syntaxes.
    fn string(&mut self) -> Result<Tok, Error> {
        let start = self.pos;
        let mut chars = self.rest().char_indices().skip(1);
        let end = loop {
            match chars.next() {
                None | Some((_, '\n')) => return self.error(start, "this string is never closed on its line"),
                Some((_, '\\')) => {
                    chars.next();
                }
                Some((i, '"')) => break i + 1,
                Some(_) => {}
            }
        };
        let literal = &self.rest()[..end];
        self.pos += end;
        match sexp::read(literal) {
            Ok(items) => match items.as_slice() {
                [Sexp::Str(text, _)] => Ok(Tok::Str(text.clone())),
                _ => unreachable!("a quoted literal reads as one string"),
            },
            // The reader's error counts from the literal's start; report it at the literal.
            Err(Error(msg)) => {
                let detail = msg.split_once(": ").map_or(msg.as_str(), |(_, d)| d);
                self.error(start, detail)
            }
        }
    }

    fn symbol(&mut self) -> Result<Tok, Error> {
        let rest = self.rest();
        for sym in SYMBOLS {
            if !rest.starts_with(sym) {
                continue;
            }
            // A mode letter (`-s`, `<u`) counts only when no name character follows it, so
            // `a -sum` is `a - sum` (grammar note 1).
            let mode_letter = sym.ends_with(['u', 's']);
            if mode_letter && rest[sym.len()..].starts_with(is_name_char) {
                continue;
            }
            self.pos += sym.len();
            return Ok(Tok::Sym(sym));
        }
        let c = self.peek().expect("symbol() is called before the end");
        self.error(self.pos, &format!("`{c}` isn't part of Weft's syntax"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(src: &str) -> Vec<Tok> {
        lex(src).unwrap().into_iter().map(|t| t.tok).collect()
    }

    fn name(s: &str) -> Tok {
        Tok::Name(s.to_string())
    }

    #[test]
    fn names_keywords_and_numbers() {
        assert_eq!(
            toks("fn f_1 _x _ 42 5w"),
            vec![Tok::Kw("fn"), name("f_1"), name("_x"), Tok::Kw("_"), Tok::Int("42".into()), Tok::Word("5w".into()), Tok::Eof]
        );
    }

    #[test]
    fn mode_letters_only_when_nothing_follows() {
        assert_eq!(toks("a -s b"), vec![name("a"), Tok::Sym("-s"), name("b"), Tok::Eof]);
        assert_eq!(toks("a - s"), vec![name("a"), Tok::Sym("-"), name("s"), Tok::Eof]);
        assert_eq!(toks("a -sum"), vec![name("a"), Tok::Sym("-"), name("sum"), Tok::Eof]);
        assert_eq!(toks("a <=u b"), vec![name("a"), Tok::Sym("<=u"), name("b"), Tok::Eof]);
        assert_eq!(toks("a +% b"), vec![name("a"), Tok::Sym("+%"), name("b"), Tok::Eof]);
    }

    #[test]
    fn longest_symbol_wins() {
        assert_eq!(toks("|> || | -> - :: :"), vec![
            Tok::Sym("|>"), Tok::Sym("||"), Tok::Sym("|"), Tok::Sym("->"), Tok::Sym("-"), Tok::Sym("::"), Tok::Sym(":"), Tok::Eof
        ]);
    }

    #[test]
    fn comments_and_positions() {
        let t = lex("a // b\n  c").unwrap();
        assert_eq!((t[0].pos, t[1].pos), (0, 9));
        assert_eq!(t[1].tok, name("c"));
    }

    #[test]
    fn strings_decode_like_the_reader() {
        assert_eq!(toks(r#""a\n\u{41}" x"#), vec![Tok::Str("a\nA".into()), name("x"), Tok::Eof]);
    }

    #[test]
    fn errors_point_at_the_problem() {
        assert_eq!(lex("x = 5x").unwrap_err().0, "1:5: a number can't run into a name; a `W32` literal is written `5w`");
        assert_eq!(lex("\n  \"abc").unwrap_err().0, "2:3: this string is never closed on its line");
        assert_eq!(lex("a @ b").unwrap_err().0, "1:3: `@` isn't part of Weft's syntax");
    }
}
