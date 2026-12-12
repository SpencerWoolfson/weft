//! Interaction-combinator runtime.
//!
//! - `net`: re-exports the shared net IR crate, plus `Machine` / `interact` (rules).
//! - `store`: reference-counted heap for handle VALs.
//! - `singlethread`: the reference runtime.
//! - `multithread`: the parallel runtime.
//! - `native`: compiled constructors for fast `REF` expansion (from `net`).
//! - `syntax`: `.ic` text (from `net`) plus heap readback and [`syntax::load`].
//! - `stats`: interactions per rule, peak live nodes and span, for measuring runs.
//! - `census`: bit / field histograms for the node-layout project (opt-in Tracer).
//! - `generated`: hand-written straight-line expansion for one definition (`straight-line-calls.md`
//!   step 4, a proof of concept, not the real generator).
//! - `layout_est`: static template estimates for Phase 2 prep (no reduction changes).
//! - `viz`: TUI net walk (ratatui) and Graphviz `--dot` export.
//!
//! Prereduce lives in the `net` crate (compiler-phase). Sorting networks live in `compiler` / `elaborator`.

pub mod census;
pub mod generated;
pub mod layout_est;
pub mod multithread;
pub mod native;
pub mod net;
pub mod singlethread;
pub mod slot_census;
pub mod stats;
pub mod store;
pub mod syntax;
pub mod trace;
pub mod viz;
