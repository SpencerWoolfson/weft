//! The elaborator: parse, check, specialize core S-expressions (`runtime-notes.md` §8).
//! Output is a checked, length-specialized [`lang::Module`]. Main-language sugar is handled
//! by the `desugar` package before this stage; S-expressions come from `sexp`.

pub mod ast;
pub mod check;
pub mod eval;
pub mod sexp;
pub mod specialize;
pub mod usage;

use lang::Syntax;
use sexp::{Error, Fresh, Sexp};

/// Elaborates core S-expressions: parse, check, specialize.
/// `fresh` should be the same supply `desugar::from_src` used, so generated names stay unique.
pub fn elaborate_sexps(src: &str, sexps: &[Sexp], fresh: &Fresh) -> Result<ast::Module, Error> {
    elaborate_sexps_in(src, sexps, fresh, Syntax::Core)
}

/// Like [`elaborate_sexps`], for a program whose source `src` is in `syntax`, so type errors show
/// types and code the way it writes them: pass `Syntax::Surface` for a `.wf` program
/// (`Syntax::of_path`).
pub fn elaborate_sexps_in(src: &str, sexps: &[Sexp], fresh: &Fresh, syntax: Syntax) -> Result<ast::Module, Error> {
    let mut module = ast::parse_sexps(src, sexps, fresh)?;
    check::check_in(src, &mut module, syntax)?;
    module.defs = specialize::specialize(src, module.defs)?;
    Ok(module)
}

/// Reads and elaborates **core** source (no main-language sugar).
/// For sugared programs, call `desugar::from_src` then [`elaborate_sexps`].
pub fn elaborate(src: &str) -> Result<ast::Module, Error> {
    let fresh = Fresh::from_src(src);
    let sexps = sexp::read(src)?;
    elaborate_sexps(src, &sexps, &fresh)
}
