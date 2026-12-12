//! Net visualization.
//!
//! - [`tui`]: walk the graph in the terminal (ratatui — yes, the Remy pun).
//! - [`dot`]: Graphviz export when you want a static dump.
//! - [`graph`]: shared layout snapshot (shapes, colors, active edges).

mod dot;
mod graph;
mod tui;

pub use dot::to_dot;
pub use tui::walk;
