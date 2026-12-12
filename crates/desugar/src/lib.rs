//! Main-language tree → core S-expressions (`proposals/done/sugar-layer.md` Phase 4–5).
//!
//! Depends on `sugar`, `surface`, `sexp` and `sortnet` only — not on `lang`.
//! Phase 5: every expansion is marked; [`resugar`] is the left inverse.

mod resugar;
mod rewrite;

use sexp::{Error, Fresh, Sexp};
use sugar::Module;

pub use resugar::resugar;
pub use rewrite::desugar;

/// Read, parse as sugar, and rewrite to core S-expressions.
/// `Fresh` is chosen from the surface text so the elaborator can share it.
pub fn from_src(src: &str) -> Result<(Fresh, Vec<Sexp>), Error> {
    let fresh = Fresh::from_src(src);
    let module = sugar::parse(src)?;
    let sexps = desugar(&module, &fresh)?;
    Ok((fresh, sexps))
}

/// Like [`from_src`], for a program in the surface syntax (`.wf`, `work/surface-syntax.md`). The
/// surface parser gives the core S-expressions the same program would read as, so from there the
/// path is the one `from_src` takes.
pub fn from_wf_src(src: &str) -> Result<(Fresh, Vec<Sexp>), Error> {
    let fresh = Fresh::from_src(src);
    let sexps = wf_to_core(src, &fresh)?;
    Ok((fresh, sexps))
}

/// The core of a `.wf` program, with fresh names from `fresh`. Tests comparing a `.wf` with its
/// `.sexpr` twin pass the twin's stem, since the two texts can lead to different stems.
pub fn wf_to_core(src: &str, fresh: &Fresh) -> Result<Vec<Sexp>, Error> {
    let sexps = surface::parse(src)?;
    let module = sugar::parse_sexps(src, &sexps)?;
    desugar(&module, fresh)
}

/// Picks the parser by the file's extension: `.wf` is the surface syntax, anything else is
/// S-expressions.
pub fn from_path_src(path: &str, src: &str) -> Result<(Fresh, Vec<Sexp>), Error> {
    if path.ends_with(".wf") { from_wf_src(src) } else { from_src(src) }
}

/// Desugar an already-parsed main-language module.
pub fn desugar_module(module: &Module, fresh: &Fresh) -> Result<Vec<Sexp>, Error> {
    desugar(module, fresh)
}
