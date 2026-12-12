//! Main-language syntax tree: parse and print (`proposals/done/sugar-layer.md` Phase 4).
//!
//! Depends on `sexp` only. Desugaring to core S-expressions lives in the `desugar` package.

pub mod ast;
pub mod parse;
mod print;
pub mod words;

pub use ast::{Binding, CondArm, Expr, ExprKind, Item, MatchArm, Module};
pub use parse::{parse, parse_sexps};
pub use words::{OPS, WORD_DERIVED, WORD_OPS, is_core_head, is_derived_cmp};
