//! S-expression values: atoms, strings and lists, with source offsets.

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Sexp {
    Atom(String, usize),    // text, offset of its first character
    Str(String, usize),     // a decoded UTF-8 string, offset of the opening `"`
    List(Vec<Sexp>, usize), // items, offset of the `(`
}

impl Sexp {
    pub fn pos(&self) -> usize {
        match self {
            Sexp::Atom(_, pos) | Sexp::Str(_, pos) | Sexp::List(_, pos) => *pos,
        }
    }
}

// Prints an S-expression back as text, with single spaces between items.
impl fmt::Display for Sexp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Sexp::Atom(text, _) => f.write_str(text),
            Sexp::Str(text, _) => write!(f, "{}", quote(text)),
            Sexp::List(items, _) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str(")")
            }
        }
    }
}

// The same escapes the reader accepts, so printing a string parses back to it.
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
