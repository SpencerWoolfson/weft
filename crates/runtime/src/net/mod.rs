//! Net IR re-exports from the `net` crate, plus this package's interaction rules.
//!
//! Data types (`Port`, `Book`, …) and `.ic` syntax live in `net`. `Machine`, `interact`, and the
//! rest of the reducer API live in [`rules`].

pub use net::*;

mod rules;
pub use rules::*;
