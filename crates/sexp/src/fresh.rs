//! Fresh-name stems chosen once from the surface source text.
//!
//! The shortest of `_s`, `__s`, … that does not appear in the source. Macro expansions and
//! generated binders start with this stem so they cannot capture a user name. Chosen once from the
//! original text and shared through desugar and parse (`proposals/done/sugar-layer.md` §5.2).

use std::cell::Cell;

/// The shortest of `_s`, `__s`, … that appears nowhere in `src`.
pub fn fresh_stem(src: &str) -> String {
    (1..)
        .map(|k| "_".repeat(k) + "s")
        .find(|p| !src.contains(p.as_str()))
        .unwrap()
}

/// A stem plus a counter so each expansion gets its own prefix (`stem`, then `0_`, `1_`, …).
#[derive(Debug)]
pub struct Fresh {
    stem: String,
    expansions: Cell<usize>,
}

impl Fresh {
    pub fn from_src(src: &str) -> Self {
        Self {
            stem: fresh_stem(src),
            expansions: Cell::new(0),
        }
    }

    pub fn from_stem(stem: impl Into<String>) -> Self {
        Self {
            stem: stem.into(),
            expansions: Cell::new(0),
        }
    }

    pub fn stem(&self) -> &str {
        &self.stem
    }

    /// The start of the names one macro expansion binds: `stem`, then a number of its own.
    pub fn prefix(&self) -> String {
        let n = self.expansions.get();
        self.expansions.set(n + 1);
        format!("{}{n}_", self.stem)
    }
}
