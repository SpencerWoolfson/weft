//! Shared S-expression values, reader, fresh names and deep stack growth
//! (`proposals/done/sugar-layer.md` Phase 2).
//!
//! Used by `desugar` and by `lang` (markers on the elaborated core). Named `sexp`, not `syntax`,
//! so it does not collide with `net::syntax`.

mod deep;
mod fresh;
mod read;
mod value;

pub use deep::{deep, with_stack};
pub use fresh::{Fresh, fresh_stem};
pub use read::{Error, line_col, read};
pub use value::{Sexp, quote};
