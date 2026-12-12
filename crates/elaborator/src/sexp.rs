//! Re-exports the shared `sexp` package for elaborator callers (`host`, tests).
//! Ownership lives in that package (`proposals/done/sugar-layer.md` Phase 2).

pub use ::sexp::{Error, Fresh, Sexp, deep, fresh_stem, line_col, quote, read, with_stack};
