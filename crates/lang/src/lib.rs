//! Elaborated core: the mid IR types shared by the elaborator and the compiler
//! (`runtime-notes.md` §1, §7; `proposals/done/mid-split.md`).
//!
//! This package holds trees and pure helpers only. S-expression values, `deep` and the reader live
//! in `sexp` (`proposals/done/sugar-layer.md` Phase 2).

pub mod ast;
pub mod quantity;
pub mod syntax;

pub use ast::*;
pub use quantity::{Affine, Quantity};
pub use syntax::Syntax;
pub use sexp::{Sexp, deep, quote};
