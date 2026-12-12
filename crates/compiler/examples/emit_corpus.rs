//! Emit checked-in .ic fixtures for the runtime IPS corpus.
//!   cargo run -p compiler --example emit_corpus

fn strip_comments(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n")
}


fn compile(src: &str) -> compiler::Emitted {
    let (fresh, sexps) = desugar::from_src(src).unwrap_or_else(|e| panic!("{e}"));
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
    compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"))
}

fn main() {
    let root = env!("CARGO_MANIFEST_DIR");
    for name in ["sieve", "msort", "alphabeta"] {
        let path = format!("{root}/../../programs/{name}.sexpr");
        let src = strip_comments(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}")));
        let out = compile(&src);
        let dest = format!("{root}/../runtime/programs/{name}.ic");
        let text = out.text();
        std::fs::write(&dest, &text).unwrap_or_else(|e| panic!("{dest}: {e}"));
        eprintln!("wrote {dest} ({} bytes)", text.len());
    }
}
