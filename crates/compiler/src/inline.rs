//! One-level tail inline of self- and parent-calls on lowered definitions (runtime-notes §9,
//! "Inline tail calls and prereduce").
//!
//! A tail `Call` to the same definition is replaced by binding that definition's parameters to the
//! call arguments and splicing its body once. A lifted if/match arm that tails to its owning
//! definition (`collatz.m2.1` → `collatz`) gets the same treatment: the parent's body (usually a
//! table) is spliced once, so the recursive step skips one `REF` expand.
//!
//! The new body is not scanned again, so recursion does not unroll forever. Only a direct parent
//! (name prefix `g.`) is inlined — not an arbitrary callee — so an arm that calls a helper stays
//! a call. Earlier parent-arm attempts that rewrote more broadly broke `histogram`; this rule is
//! the narrow one that still drops Collatz / Mandelbrot loop interactions.

use std::collections::HashMap;

use lang::Pattern;
use crate::lower::{LDef, LExpr, Param};

/// Inline one level of self- and parent-tail calls in every definition.
pub fn inline_self_tails(defs: Vec<LDef>) -> Vec<LDef> {
    let by_name: HashMap<String, LDef> = defs.iter().map(|d| (d.name.clone(), d.clone())).collect();
    defs.into_iter()
        .map(|d| {
            let Some(g) = tail_callee(&d.body).map(str::to_string) else {
                return d;
            };
            let Some(callee) = by_name.get(&g) else {
                return d;
            };
            if !is_self_or_parent(&d.name, &g) {
                return d;
            }
            let body = map_tail(d.body, |call| match call {
                LExpr::Call(_, args) if args.len() == callee.params.len() => {
                    apply_params(&callee.params, args, callee.body.clone())
                }
                other => other,
            });
            LDef { body, ..d }
        })
        .collect()
}

/// `g` is this def, or this def is a lowered arm / nested table of `g` (`g.…`).
fn is_self_or_parent(def_name: &str, g: &str) -> bool {
    def_name == g || def_name.starts_with(&format!("{g}."))
}

// These two walk only down a chain of `let`s, which can be tens of thousands long (a large `sort`),
// so they loop instead of recursing: no stack per `let`, and no need for `deep`.

fn tail_callee(mut e: &LExpr) -> Option<&str> {
    while let LExpr::Let(_, _, body) = e {
        e = body;
    }
    match e {
        LExpr::Call(g, _) => Some(g.as_str()),
        _ => None,
    }
}

fn map_tail(mut e: LExpr, f: impl FnOnce(LExpr) -> LExpr) -> LExpr {
    let mut spine = Vec::new();
    while let LExpr::Let(p, v, body) = e {
        spine.push((p, v));
        e = *body;
    }
    let mut out = f(e);
    for (p, v) in spine.into_iter().rev() {
        out = LExpr::Let(p, v, Box::new(out));
    }
    out
}

/// Simultaneous parameter binding: evaluate every arg in the caller's env, then bind params.
/// Nesting `Let x = arg_x` around `Let y = arg_y` is wrong when `arg_y` mentions `x` (histogram's
/// `Get(h, i)` saw the already-incremented `i`; encode-at's push saw the new `prev`/`run`).
fn apply_params(params: &[Param], args: Vec<LExpr>, body: LExpr) -> LExpr {
    debug_assert_eq!(params.len(), args.len());
    let temps: Vec<String> = (0..params.len()).map(|i| format!(".inl{i}")).collect();
    // Inner: `.inl0`/` .inl1`/… → real parameter names (or tuple destructure).
    let body = params.iter().zip(temps.iter()).rev().fold(body, |body, (p, tmp)| match p {
        Param::Name(x) => {
            LExpr::Let(Pattern::Name(x.clone()), Box::new(LExpr::Var(tmp.clone())), Box::new(body))
        }
        Param::Tuple(xs) => bind_tuple(xs, LExpr::Var(tmp.clone()), body),
    });
    // Outer: bind each temp to its arg while caller names are still in scope.
    temps.into_iter().zip(args).rev().fold(body, |body, (tmp, arg)| {
        LExpr::Let(Pattern::Name(tmp), Box::new(arg), Box::new(body))
    })
}

/// Bind a right-nested pair spine `arg` to names `xs`, then `body`.
fn bind_tuple(xs: &[String], arg: LExpr, body: LExpr) -> LExpr {
    match xs {
        [] => LExpr::Let(Pattern::Name("_".into()), Box::new(arg), Box::new(body)),
        [x] => LExpr::Let(Pattern::Name(x.clone()), Box::new(arg), Box::new(body)),
        [x, rest @ ..] => {
            let rest_name = format!("{x}.__tl");
            let body = bind_tuple(rest, LExpr::Var(rest_name.clone()), body);
            LExpr::Let(
                Pattern::Pair(x.clone(), rest_name),
                Box::new(arg),
                Box::new(body),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use elaborator::elaborate;
    use crate::emit::emit;
    use crate::lower::lower;

    #[test]
    fn self_tail_def_inlines_once() {
        // A def whose body is only a self-call (after a let) gets one unroll.
        let src = r#"
          (def (wrap (n Nat)) Nat n)
          (def (loop (n Nat)) Nat (let (m n) (loop m)))
          (def (main) Nat (wrap 0))
        "#;
        // `loop` tails to itself; after inline the outer body is lets + the original loop body
        // (still containing a nested self-call). Emit must stay well-formed.
        let defs = inline_self_tails(lower(elaborate(src).unwrap()));
        let loop_def = defs.iter().find(|d| d.name == "loop").unwrap();
        assert!(
            !matches!(&loop_def.body, LExpr::Call(g, _) if g == "loop"),
            "top-level body should not be Call(loop): {:?}",
            loop_def.body
        );
        let text = emit(&defs).text;
        assert!(text.contains("@loop"));
    }

    #[test]
    fn if_arm_parent_call_inlines_once() {
        let src = "(def (f (n Nat)) Nat (if (< n 1) n (f (- n 1)))) (def (main) Nat (f 3))";
        let defs = inline_self_tails(lower(elaborate(src).unwrap()));
        let arm = defs
            .iter()
            .find(|d| {
                d.name.starts_with("f.")
                    && matches!(&d.body, LExpr::Call(g, _) if g == "f")
            });
        assert!(arm.is_none(), "recursive arm should no longer be Call(f)");
        // The recursive arm's body is lets + the parent's table (one level; arms still named).
        // Exact if table is [else, then]: else (`f.m1.0`) held the recursive call.
        let spliced = defs
            .iter()
            .find(|d| d.name == "f.m1.0")
            .expect("else-arm f.m1.0");
        assert!(
            !matches!(tail_callee(&spliced.body), Some("f")),
            "parent tail should be inlined: {:?}",
            spliced.body
        );
        let text = emit(&defs).text;
        assert!(text.contains("@f"));
        assert!(text.contains("@f.m1.0"));
    }

    #[test]
    fn simultaneous_args_do_not_see_rebound_params() {
        // `Get(h, i)` must use the caller's `i`, not the already-bound `i+1` (histogram bug).
        let src = r#"
          (def (go (ω h Array) (i Nat) (best Nat)) Nat
            (if (< i (len h))
                (go h (+ i 1) (max best (get h i)))
                best))
          (def (main) Nat (go (array 0 0) 0 0))
        "#;
        let defs = inline_self_tails(lower(elaborate(src).unwrap()));
        let arm = defs.iter().find(|d| d.name == "go.m1.1").expect("then-arm");
        let text = format!("{:?}", arm.body);
        // Fresh temps wrap the Get before `i` is rebound.
        assert!(
            text.contains("Get") && text.contains(".inl"),
            "expected temp-bound args around Get: {text}"
        );
    }

    #[test]
    fn helper_call_in_arm_is_not_inlined() {
        // An arm that tails to a different def must stay a call (not treated as parent).
        let src = r#"
          (def (inc (n Nat)) Nat (+ n 1))
          (def (f (n Nat)) Nat (if (< n 1) n (inc n)))
          (def (main) Nat (f 3))
        "#;
        let defs = inline_self_tails(lower(elaborate(src).unwrap()));
        let arm = defs
            .iter()
            .find(|d| d.name.starts_with("f.m1.") && tail_callee(&d.body) == Some("inc"))
            .expect("else arm should still call inc");
        assert_eq!(tail_callee(&arm.body), Some("inc"));
    }
}
