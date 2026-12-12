//! Quantity census, step 1 of `work/quantities.md` §7.
//!
//!   cargo run -p compiler --example quantity_census [extra.sexpr …]
//!
//! For every program in `programs/` (and any extra files), lists each binder that its body uses
//! more than its type's default quantity allows (`elaborator::usage::default_quantity`): the
//! binders that would need an explicit `ω` if the defaults were enforced. Nothing is rejected.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use elaborator::check::{Finding, census};
use sexp::line_col;

fn findings(src: &str) -> Result<Vec<Finding>, String> {
    let (fresh, sexps) = desugar::from_src(src).map_err(|e| e.to_string())?;
    let module = elaborator::ast::parse_sexps(src, &sexps, &fresh).map_err(|e| e.to_string())?;
    census(src, &module).map_err(|e| e.to_string())
}

// A coarse name for a type, for the summary: `List` for every data type named List, and so on.
fn kind(f: &Finding) -> String {
    let t = f.ty.to_string();
    t.split([' ', '(', ')']).find(|w| !w.is_empty()).unwrap_or("?").to_string()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<PathBuf> = fs::read_dir(root.join("programs"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "sexpr"))
        .collect();
    paths.sort();
    paths.extend(std::env::args().skip(1).map(PathBuf::from));

    let (mut programs, mut clean, mut total) = (0, 0, 0);
    let mut by_kind: BTreeMap<String, usize> = BTreeMap::new();
    for path in &paths {
        let name = path.file_name().unwrap().to_string_lossy();
        let src = fs::read_to_string(path).unwrap();
        programs += 1;
        match findings(&src) {
            Err(e) => println!("{name}: does not check: {e}"),
            Ok(fs) if fs.is_empty() => clean += 1,
            Ok(fs) => {
                println!("{name}:");
                for f in &fs {
                    let (line, col) = line_col(&src, f.pos);
                    let how = if f.written { "written" } else { "default" };
                    println!("  {line}:{col}  {}  `{}` : {}  used {}, {how} {}", f.def, f.binder, f.ty, f.used, f.declared);
                    *by_kind.entry(kind(f)).or_default() += 1;
                }
                total += fs.len();
            }
        }
    }
    println!();
    println!("{programs} programs, {clean} need no annotation, {total} binders would need ω");
    for (k, n) in by_kind {
        println!("  {k:<10} {n}");
    }
}
