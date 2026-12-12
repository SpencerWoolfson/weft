//! Sorting networks shared by desugar and the compiler (`proposals/done/sugar-layer.md` Phase 3).
//!
//! [`network`] is the layered representation used to expand `(sort …)`. [`plan`] turns a
//! selection network into live/dead binder steps for `(top k)`. [`emit`] is the flat bitonic
//! `.ic` emitter (`.MN` / `.MX`).

pub mod emit;
pub mod network;
pub mod plan;
