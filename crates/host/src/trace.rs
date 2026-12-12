//! `host --trace FILE program.wf`: compiles a program as `console::run` does, then records its run
//! round by round as JSON (`runtime::trace`), for the diagrams and animations of
//! `work/docs-and-outreach.md` §3.
//!
//! A zero-argument `main` only, as for `--emit-rs`: a trace is a picture of a small computation,
//! and console input would add nodes that aren't the program's.

use elaborator::sexp::Error;
use runtime::trace::Trace;

/// The trace of `src`'s `main`; `Trace::to_json` writes it out. `path` only chooses the syntax.
pub fn trace(path: &str, src: &str) -> Result<Trace, Error> {
    let program = crate::compile_closed(path, src, "--trace")?;
    let main = program.id("main").expect("the compiler keeps `main`");
    runtime::trace::trace(&program, main).map_err(Error)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn traces_a_surface_program() {
        let t = trace("t.wf", "fn main() -> Nat { (1 + 2) + (3 + 4) }").unwrap();
        assert_eq!(t.result, "#10u");
        assert!(t.to_json().contains("\"result\":\"#10u\""));
    }

    #[test]
    fn rejects_input() {
        let Err(e) = trace("t.wf", "fn main(input: Stream) -> Stream { input }") else {
            panic!("a `main` with input traced");
        };
        assert!(e.0.contains("--trace supports only a `main` without input"), "{}", e.0);
    }
}
