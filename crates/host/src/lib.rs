//! Host library: console driver linking the elaborator/compiler to the runtime.

pub mod console;
pub mod decode;
pub mod formats;
pub mod emit;
pub mod show;
pub mod threads;
pub mod trace;

use elaborator::elaborate_sexps_in;
use elaborator::sexp::{Error, line_col};
use net::syntax::Program;

/// Compile `src`, whose `main` must take no input, to a program ready to run (natives compiled).
/// `what` names the feature in the error, as in "--trace supports only a `main` without input".
/// `path` only chooses the syntax.
pub fn compile_closed(path: &str, src: &str, what: &str) -> Result<Program, Error> {
    let (fresh, sexps) = desugar::from_path_src(path, src)?;
    let module = elaborate_sexps_in(src, &sexps, &fresh, lang::Syntax::of_path(path))?;
    let Some(main) = module.defs.iter().find(|d| d.name == "main") else {
        return Err(Error("no `main` definition".to_string()));
    };
    if !main.params.is_empty() {
        let (line, col) = line_col(src, main.pos);
        return Err(Error(format!("{line}:{col}: {what} supports only a `main` without input")));
    }
    let mut program = compiler::compile_module(module).map_err(|e| Error(e.0))?.program;
    program.book.compile_natives();
    Ok(program)
}
