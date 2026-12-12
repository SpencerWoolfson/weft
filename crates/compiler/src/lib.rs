//! The compiler: deferred macros through emit to a prereduced net [`Program`](net::syntax::Program)
//! (`runtime-notes.md` §8; `proposals/done/mid-split.md`).
//!
//! Input is an elaborated [`lang::Module`] (from the elaborator). This package depends on `lang`,
//! `net` and `sortnet` only.

pub mod constants;
pub mod data;
pub mod deferred;
pub mod emit;
pub mod error;
pub mod inline;
pub mod lower;

pub use deferred::deferred;
pub use emit::{EmitText, Emitted, Site};
pub use error::Error;

use lang::Module;

/// Compiles an elaborated module to a prereduced net program. The module must define `main`
/// (the elaborator's `check` already requires that `main`'s plugs are Streams or Lines).
pub fn compile_module(module: Module) -> Result<Emitted, Error> {
    if !module.defs.iter().any(|d| d.name == "main") {
        return Err(Error("no `main` definition: the runtime runs `main`".to_string()));
    }
    let module = Module { defs: deferred(module.defs), ..module };
    let module = Module { defs: constants::constants(module.defs), ..module };
    let defs = inline::inline_self_tails(lower::lower(module));
    let EmitText { text, sites } = emit::emit(&defs);
    let mut program = net::syntax::parse(&text)
        .and_then(|defs| net::syntax::assemble(&defs))
        .map_err(|e| Error(e.to_string()))?;
    net::prereduce::prereduce_book(&mut program.book);
    Ok(Emitted { program, sites })
}
