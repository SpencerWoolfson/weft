//! Weft's surface syntax, "Rust meets Lean" (`work/surface-syntax.md`), read into core
//! S-expressions. `grammar/Weft.cf` is the specification.
//!
//! The parser builds the same S-expressions a `.sexpr` program would be read as, with positions in
//! the `.wf` text, so `sugar::parse_sexps` and everything after it run unchanged (§10.1).
//!
//! Depends on `sexp`, and on `sugar` for the printer (`print`), which writes a `.sexpr` program
//! in the surface syntax.

pub mod lex;
pub mod parse;
pub mod pattern;

pub mod print;

pub use parse::{parse, parse_expr, parse_type};
pub use print::{print_module, surface_name};
