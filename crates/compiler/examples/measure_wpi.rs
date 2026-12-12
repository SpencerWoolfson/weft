//! Compile a few programs and write .ic under /tmp/wpi_meas for the runtime runner.
fn strip_comments(src: &str) -> String {
    src.lines().filter(|l| !l.trim_start().starts_with(';')).collect::<Vec<_>>().join("\n")
}

fn compile(src: &str) -> compiler::Emitted {
    let (fresh, sexps) = desugar::from_src(src).unwrap_or_else(|e| panic!("{e}"));
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
    compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"))
}

fn main() {
    let root = env!("CARGO_MANIFEST_DIR");
    let out_dir = std::env::args().nth(1).unwrap_or_else(|| "/tmp/wpi_meas".into());
    std::fs::create_dir_all(&out_dir).unwrap();
    let fib = r#"(def (fib (n Nat)) Nat
      (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
    (def (main) Nat (fib 20))"#;
    for (name, src) in [
        ("fib20", fib.to_string()),
        ("fib27", fib.replace("(fib 20)", "(fib 27)")),
    ] {
        let out = compile(&src);
        let dest = format!("{out_dir}/{name}.ic");
        std::fs::write(&dest, out.text()).unwrap();
        eprintln!("wrote {dest}");
    }
    for name in ["sieve", "msort", "alphabeta"] {
        let path = format!("{root}/../../programs/{name}.sexpr");
        let src = strip_comments(&std::fs::read_to_string(&path).unwrap());
        let out = compile(&src);
        let dest = format!("{out_dir}/{name}.ic");
        std::fs::write(&dest, out.text()).unwrap();
        eprintln!("wrote {dest}");
    }
}
