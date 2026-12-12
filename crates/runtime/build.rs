// Generates straight-line-calls step 5's unfused ("flat") functions for the runtime programs
// corpus, so `generated::tests` can compile and run real generated code, not just inspect text.
// Every definition in every corpus program gets a function; if any of `net::codegen`'s output
// fails to compile, `cargo build` fails here, which is itself a corpus-wide check on the generator
// (a syntactically or type-invalid function for any definition's `Flat` plan breaks the build).

use std::fmt::Write as _;

const PROGRAMS: [&str; 6] = ["fib", "bep", "msort", "sieve", "alphabeta", "bs"];

fn sanitize(name: &str) -> String {
    name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect()
}

fn main() {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let out_dir = std::env::var("OUT_DIR").unwrap();
    let mut flat_out = String::new();
    let mut fused_out = String::new();
    let mut dispatch_out = String::new();

    let mut entries: Vec<(String, String)> = Vec::new();
    for prog in PROGRAMS {
        let path = format!("{manifest_dir}/programs/{prog}.ic");
        println!("cargo:rerun-if-changed={path}");
        entries.push((prog.to_string(), std::fs::read_to_string(&path).unwrap()));
    }
    // step 9: a definition that bakes a constant into its own body (as `@sieve.c2_1000`'s `.LT
    // #1000u` does) compiles that value into the generated function at *this* build, not at
    // whatever size a caller later asks the interpreter to run — rewriting `sieve.ic`'s text at
    // bench time (as the plain interpreter path can, since it re-reads the Book fresh every call)
    // and still expecting the `sieve` dispatch above to agree is wrong: it's stale against the old
    // constant (confirmed as the exact bug this guards against — the generated run silently
    // computed π(1000) = 168 instead of π(1,000,000) = 78,498). So a differently-*sized* program
    // needs its own dispatch, generated here from that program's own text, the same way every
    // other entry is. These two match `research/straight-line-calls-flat.md` §7's reproduce script.
    let sieve = entries.iter().find(|(name, _)| name == "sieve").unwrap().1.clone();
    entries.push(("sieve1m".to_string(), sieve.replace("1000", "1000000")));
    let msort = entries.iter().find(|(name, _)| name == "msort").unwrap().1.clone();
    entries.push(("msort100k".to_string(), msort.replace("#1000u ~ ?[@gen", "#100000u ~ ?[@gen")));

    for (prog, src) in &entries {
        let defs = net::syntax::parse(src).unwrap_or_else(|e| panic!("{prog}: {e}"));
        let mut program = net::syntax::assemble(&defs).unwrap_or_else(|e| panic!("{prog}: {e}"));
        program.book.compile_natives();
        let mut flat_names = Vec::new();
        let mut fused_names = Vec::new();
        for (i, name) in program.names.iter().enumerate() {
            let native = &program.book.native[i];
            let fn_name = format!("gen_{prog}_{}", sanitize(name));
            let _ = writeln!(flat_out, "// {prog}: {name}");
            flat_out.push_str(&net::codegen::generate_flat_fn(&fn_name, "crate::net", native));
            flat_out.push('\n');
            flat_names.push(format!("crate::generated::flat::{fn_name}"));
            let mut shapes = Vec::new();
            for (k, plan) in native.fused.iter().enumerate() {
                let fn_name = format!("gen_{prog}_{}_shape{k}", sanitize(name));
                let _ = writeln!(fused_out, "// {prog}: {name}, shape {k}");
                fused_out.push_str(&net::codegen::generate_fused_fn(&fn_name, "crate::net", plan));
                fused_out.push('\n');
                shapes.push(format!("crate::generated::fused::{fn_name}"));
            }
            fused_names.push(shapes);
        }
        // step 7: one dispatch function per program, covering every one of its definitions, so
        // `generated::tests` can run a whole corpus program through `reduce_with` as the oracle.
        let dispatch_fn = format!("try_ref_{prog}");
        let _ = writeln!(dispatch_out, "// {prog}");
        dispatch_out.push_str(&net::codegen::generate_dispatch_fn(
            &dispatch_fn,
            "crate::net",
            &flat_names,
            &fused_names,
        ));
        dispatch_out.push('\n');
    }
    std::fs::write(format!("{out_dir}/generated_flat.rs"), flat_out).unwrap();
    std::fs::write(format!("{out_dir}/generated_fused.rs"), fused_out).unwrap();
    std::fs::write(format!("{out_dir}/generated_dispatch.rs"), dispatch_out).unwrap();
}
