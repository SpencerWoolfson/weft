//! Deferred macros: expand `(sort v)` and `(top k v)` after specialization, before lowering.
//!
//! Builds elaborated [`Expr`] trees directly from [`sortnet`], so this package does not need the
//! elaborator's parser (package graph: compiler → lang, net, sortnet).

use lang::deep;
use lang::{Def, Expr, ExprKind, Op, Pattern, Sexp};
use sortnet::{network, plan};

/// After specialization: replace every `(sort v)` / `(top k v)` with its network.
/// The networks bind new names the checker never saw; each is a Nat, so it goes in `def.shared`.
pub fn deferred(mut defs: Vec<Def>) -> Vec<Def> {
    for def in &mut defs {
        expand_deferred(&mut def.body, &mut def.shared);
    }
    defs
}

fn expand_deferred(e: &mut Expr, shared: &mut Vec<String>) {
    deep(|| expand_deferred_node(e, shared))
}

fn expand_deferred_node(e: &mut Expr, shared: &mut Vec<String>) {
    for child in e.kind.children_mut() {
        expand_deferred(child, shared);
    }
    if !matches!(e.kind, ExprKind::SortVec(..) | ExprKind::TopVec(..)) {
        return;
    }
    e.replace_with(|e| match e.kind {
        ExprKind::SortVec(v, length, fresh) => {
            let n = length
                .and_then(|n| n.as_lit())
                .expect("specialization leaves every `(sort v)` a known length");
            sort_vector(&v, n, e.pos, &fresh, shared)
        }
        ExprKind::TopVec(k, v, length, fresh) => {
            let n = length
                .and_then(|n| n.as_lit())
                .expect("specialization leaves every `(top k v)` a known length");
            top_vector(k, &v, n, e.pos, &fresh, shared)
        }
        _ => unreachable!(),
    });
}

fn expr_at(kind: ExprKind, pos: usize) -> Expr {
    Expr { kind, pos }
}

fn var(name: impl Into<String>, pos: usize) -> Expr {
    expr_at(ExprKind::var(name), pos)
}

/// `(sort v)` on a vector of n Nats: take the vector apart, sort the values, bind v once.
fn sort_vector(v: &Expr, n: u32, pos: usize, fresh: &str, shared: &mut Vec<String>) -> Expr {
    let vector = format!("{fresh}v");
    let n = n as usize;
    let value = |i: usize| format!("{fresh}x{i}");
    let rest = |i: usize| {
        if i == n - 1 {
            value(i)
        } else {
            format!("{fresh}r{i}")
        }
    };

    let mut core = if n == 1 {
        var(&vector, pos)
    } else {
        let args: Vec<Expr> = (0..n).map(|i| var(value(i), pos)).collect();
        sort_network(&args, pos, fresh, shared)
    };

    // Take the vector apart from the inside out.
    for i in (0..n.saturating_sub(1)).rev() {
        let from = if i == 0 { vector.clone() } else { rest(i) };
        core = expr_at(
            ExprKind::Let(
                None,
                Pattern::Pair(value(i), rest(i + 1)),
                Box::new(var(from, pos)),
                Box::new(core),
            ),
            pos,
        );
    }

    // Marker then strip: same end state as the old parse_generated + strip_marks path.
    let mark = Sexp::List(
        vec![
            Sexp::Atom("sort-vector".into(), pos),
            Sexp::Atom(n.to_string(), pos),
        ],
        pos,
    );
    let core = expr_at(ExprKind::Mark(mark, Box::new(core)), pos).strip_marks();

    expr_at(
        ExprKind::Let(None, Pattern::Name(vector), Box::new(v.clone()), Box::new(core)),
        pos,
    )
}

/// `(top k v)` on a vector of n Nats: destructure, run the selection network, bind v once.
fn top_vector(k: u32, v: &Expr, n: u32, pos: usize, fresh: &str, shared: &mut Vec<String>) -> Expr {
    let k = k as usize;
    let n = n as usize;
    assert!(k >= 1 && k <= n);
    let vector = format!("{fresh}v");
    let value = |i: usize| format!("{fresh}x{i}");
    let rest = |i: usize| {
        if i == n - 1 {
            value(i)
        } else {
            format!("{fresh}r{i}")
        }
    };

    let mut core = if n == 1 {
        // `(top 1 (vec x))` is x; `(top 1 v)` of length 1 is the sole element.
        var(&vector, pos)
    } else {
        let args: Vec<Expr> = (0..n).map(|i| var(value(i), pos)).collect();
        top_network(k, &args, pos, fresh, shared)
    };

    for i in (0..n.saturating_sub(1)).rev() {
        let from = if i == 0 { vector.clone() } else { rest(i) };
        core = expr_at(
            ExprKind::Let(
                None,
                Pattern::Pair(value(i), rest(i + 1)),
                Box::new(var(from, pos)),
                Box::new(core),
            ),
            pos,
        );
    }

    let mark = Sexp::List(
        vec![
            Sexp::Atom("top-vector".into(), pos),
            Sexp::Atom(k.to_string(), pos),
            Sexp::Atom(n.to_string(), pos),
        ],
        pos,
    );
    let core = expr_at(ExprKind::Mark(mark, Box::new(core)), pos).strip_marks();

    expr_at(
        ExprKind::Let(None, Pattern::Name(vector), Box::new(v.clone()), Box::new(core)),
        pos,
    )
}

/// Sorting network on n already-bound values, as nested `let`s of `(pair (min …) (max …))`.
fn sort_network(args: &[Expr], pos: usize, fresh: &str, shared: &mut Vec<String>) -> Expr {
    let n = args.len();
    assert!(n >= 1);
    let net = network::generate(n);
    debug_assert!(
        net.channels().iter().copied().eq(0..n),
        "generate numbers channels from 0"
    );

    let name = |channel: usize, version: usize| format!("{fresh}{channel}_{version}");

    let mut bindings: Vec<(Pattern, Expr)> = Vec::new();
    for (channel, arg) in args.iter().enumerate() {
        bindings.push((Pattern::Name(name(channel, 0)), arg.clone()));
    }
    let mut version = vec![0; n];
    for layer in net.layers() {
        for pair in layer.pairs() {
            let (s, l) = (pair.small, pair.large);
            let a = var(name(s, version[s]), pos);
            let b = var(name(l, version[l]), pos);
            let min = expr_at(
                ExprKind::Op(Op::Min, Box::new(a.clone()), Box::new(b.clone())),
                pos,
            );
            let max = expr_at(ExprKind::Op(Op::Max, Box::new(a), Box::new(b)), pos);
            let value = expr_at(ExprKind::Pair(Box::new(min), Box::new(max)), pos);
            version[s] += 1;
            version[l] += 1;
            bindings.push((Pattern::Pair(name(s, version[s]), name(l, version[l])), value));
        }
    }

    let body = if n == 1 {
        var(name(0, version[0]), pos)
    } else {
        expr_at(
            ExprKind::Vec(
                (0..n)
                    .map(|channel| var(name(channel, version[channel]), pos))
                    .collect(),
            ),
            pos,
        )
    };

    lets(bindings, body, pos, shared)
}

// The bindings as nested `let`s around body. Every name they bind holds a Nat, and a compare
// reads each of its inputs twice, once for `min` and once for `max`, so all go in `shared`.
fn lets(bindings: Vec<(Pattern, Expr)>, body: Expr, pos: usize, shared: &mut Vec<String>) -> Expr {
    for (pattern, _) in &bindings {
        match pattern {
            Pattern::Name(x) => shared.push(x.clone()),
            Pattern::Pair(x, y) => shared.extend([x.clone(), y.clone()]),
        }
    }
    bindings
        .into_iter()
        .rev()
        .fold(body, |body, (pattern, value)| {
            expr_at(
                ExprKind::Let(None, pattern, Box::new(value), Box::new(body)),
                pos,
            )
        })
}

/// Selection network; dead mins are omitted (B3 mid-network erase).
fn top_network(k: usize, args: &[Expr], pos: usize, fresh: &str, shared: &mut Vec<String>) -> Expr {
    let n = args.len();
    assert!(k >= 1 && k <= n);
    let planned = plan::plan_top_k(n, k);
    let name = |channel: usize, version: usize| format!("{fresh}{channel}_{version}");

    let mut bindings: Vec<(Pattern, Expr)> = Vec::new();
    for (channel, arg) in args.iter().enumerate() {
        bindings.push((Pattern::Name(name(channel, 0)), arg.clone()));
    }
    for step in &planned.compares {
        let a = var(name(step.small, step.small_in), pos);
        let b = var(name(step.large, step.large_in), pos);
        let max = expr_at(
            ExprKind::Op(Op::Max, Box::new(a.clone()), Box::new(b.clone())),
            pos,
        );
        if step.keep_min {
            let min = expr_at(ExprKind::Op(Op::Min, Box::new(a), Box::new(b)), pos);
            let value = expr_at(ExprKind::Pair(Box::new(min), Box::new(max)), pos);
            bindings.push((
                Pattern::Pair(
                    name(step.small, step.small_out),
                    name(step.large, step.large_out),
                ),
                value,
            ));
        } else {
            bindings.push((Pattern::Name(name(step.large, step.large_out)), max));
        }
    }

    let base = n - k;
    let body = if k == 1 {
        var(name(n - 1, planned.final_version[n - 1]), pos)
    } else {
        expr_at(
            ExprKind::Vec(
                (base..n)
                    .map(|channel| var(name(channel, planned.final_version[channel]), pos))
                    .collect(),
            ),
            pos,
        )
    };

    lets(bindings, body, pos, shared)
}
