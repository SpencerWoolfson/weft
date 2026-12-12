//! Emit `.ic` for selected head-to-head programs from `.sexpr` sources.
//! Hand-written nets (sum-seq, sum-par) are left alone.
//!   cargo run -p compiler --example emit_h2h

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
    let bench = format!("{root}/../../bench/head-to-head");
    for name in ["sum-par", "bitonic", "tree-fold"] {
        let path = format!("{bench}/{name}/main.sexpr");
        let src = strip_comments(
            &std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}")),
        );
        let out = compile(&src);
        let dest = format!("{bench}/{name}/main.ic");
        let text = out.text().replace("sum-seq", "sumseq").replace("sum-par", "sumpar");
        // Avoid hyphenated @def names (assembler treats `-` as starting a redex).
        let text = text
            .lines()
            .map(|l| {
                if l.starts_with('@') && l.contains('-') && l.contains('[') {
                    l.replace('-', "_")
                } else {
                    l.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        std::fs::write(&dest, &text).unwrap_or_else(|e| panic!("{dest}: {e}"));
        eprintln!("wrote {dest} ({} bytes)", text.len());
    }
}
