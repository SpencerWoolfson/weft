//! Shared interaction-net IR: ports, values, `Book`, `.ic` syntax, and prereduce.
//!
//! The runtime depends on this for net data and calls `compile_natives` on the load path.
//! The compiler depends on it for assemble / prereduce without linking the reducers.

mod types;
pub mod codegen;
pub mod native;
pub mod prereduce;
pub mod syntax;

pub use types::*;
