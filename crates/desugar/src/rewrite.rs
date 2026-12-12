//! Walk a [`sugar::Module`] and emit core [`Sexp`]s.
//!
//! Every sugar expansion is wrapped in `(mark M …)` so the core can be read back up
//! (`proposals/done/sugar-layer.md` Phase 5; `runtime-notes.md` §8, markers).

use std::cell::{Cell, RefCell};

use sexp::deep;
use sexp::{Error, Fresh, Sexp};
use sortnet::{network, plan};
use sugar::{CondArm, Expr, ExprKind, Item, MatchArm, Module};

/// Rewrite a main-language module to core S-expressions.
pub fn desugar(module: &Module, fresh: &Fresh) -> Result<Vec<Sexp>, Error> {
    let ctx = Ctx {
        fresh,
        helpers: RefCell::new(Vec::new()),
        fold_id: Cell::new(0),
    };
    let mut items = module
        .items
        .iter()
        .map(|item| ctx.item(item))
        .collect::<Result<Vec<_>, _>>()?;
    // Fold helpers are ordinary top-level defs (the language has no recursive `let`).
    let mut helpers = ctx.helpers.into_inner();
    helpers.append(&mut items);
    Ok(helpers)
}

struct Ctx<'a> {
    fresh: &'a Fresh,
    helpers: RefCell<Vec<Sexp>>,
    fold_id: Cell<usize>,
}

impl Ctx<'_> {
    fn fresh_prefix(&self) -> String {
        self.fresh.prefix()
    }

    fn atom(&self, text: &str, pos: usize) -> Sexp {
        Sexp::Atom(text.to_string(), pos)
    }

    fn list(&self, items: Vec<Sexp>, pos: usize) -> Sexp {
        Sexp::List(items, pos)
    }

    /// `(mark M core)` — every sugar expansion carries a marker naming the form.
    fn marked(&self, marker: Sexp, core: Sexp, pos: usize) -> Sexp {
        self.list(vec![self.atom("mark", pos), marker, core], pos)
    }

    fn mark_atom(&self, name: &str, pos: usize) -> Sexp {
        self.list(vec![self.atom(name, pos)], pos)
    }

    fn item(&self, item: &Item) -> Result<Sexp, Error> {
        match item {
            Item::Def {
                head,
                params,
                result,
                body,
                pos,
            } => Ok(self.list(
                vec![
                    head.clone(),
                    params.clone(),
                    result.clone(),
                    self.expr(body)?,
                ],
                *pos,
            )),
            Item::Data { raw } | Item::Other(raw) => Ok(raw.clone()),
            Item::Mark { marker, body, pos } => Ok(self.list(
                vec![self.atom("mark", *pos), marker.clone(), self.item(body)?],
                *pos,
            )),
        }
    }

    fn expr(&self, e: &Expr) -> Result<Sexp, Error> {
        deep(|| self.expr_node(e))
    }

    fn expr_node(&self, e: &Expr) -> Result<Sexp, Error> {
        let pos = e.pos;
        Ok(match &e.kind {
            ExprKind::Atom(text) => self.atom(text, pos),
            ExprKind::Str(text) => Sexp::Str(text.clone(), pos),
            ExprKind::Not(inner) => {
                let inner = self.expr(inner)?;
                let core = self.list(
                    vec![self.atom("==", pos), inner, self.atom("false", pos)],
                    pos,
                );
                self.marked(self.mark_atom("not", pos), core, pos)
            }
            ExprKind::Cmp { op, left, right } => {
                let a = self.expr(left)?;
                let b = self.expr(right)?;
                let core = self.cmp(op, a, b, pos);
                self.marked(self.mark_atom(op, pos), core, pos)
            }
            ExprKind::MultiLet {
                head,
                bindings,
                body,
            } => {
                let mut acc = self.expr(body)?;
                for b in bindings.iter().rev() {
                    let value = self.expr(&b.value)?;
                    let binding = b.quantity.iter().cloned().chain([b.pattern.clone(), value]).collect();
                    acc = self.list(
                        vec![
                            head.clone(),
                            self.list(binding, b.pos),
                            acc,
                        ],
                        pos,
                    );
                }
                self.marked(self.mark_atom("multi-let", pos), acc, pos)
            }
            ExprKind::Let {
                head,
                quantity,
                pattern,
                value,
                body,
                binding_pos,
            } => self.list(
                vec![
                    head.clone(),
                    self.list(
                        quantity.iter().map(|q| (**q).clone()).chain([pattern.clone(), self.expr(value)?]).collect(),
                        *binding_pos,
                    ),
                    self.expr(body)?,
                ],
                pos,
            ),
            ExprKind::Sort { args, .. } => {
                let args = args
                    .iter()
                    .map(|a| self.expr(a))
                    .collect::<Result<Vec<_>, _>>()?;
                sort_network(&args, pos, &self.fresh_prefix())
            }
            ExprKind::Top { k, args } => {
                let args = args
                    .iter()
                    .map(|a| self.expr(a))
                    .collect::<Result<Vec<_>, _>>()?;
                top_network(*k as usize, &args, pos, &self.fresh_prefix())
            }
            ExprKind::TopVec { head, k, value } => self.list(
                vec![
                    head.clone(),
                    Sexp::Atom(k.to_string(), pos),
                    self.expr(value)?,
                ],
                pos,
            ),
            ExprKind::SortVec { head, value } => {
                self.list(vec![head.clone(), self.expr(value)?], pos)
            }
            ExprKind::Nullary(name) => {
                let core = self.atom(name, pos);
                let marker = self.list(
                    vec![self.atom("nullary", pos), self.atom(name, pos)],
                    pos,
                );
                self.marked(marker, core, pos)
            }
            ExprKind::Cond { arms, .. } => {
                let core = self.cond_core(arms, pos)?;
                self.marked(self.mark_atom("cond", pos), core, pos)
            }
            ExprKind::Fold {
                which,
                op,
                init,
                list,
                ..
            } => self.fold_expr(which, op, init, list, pos)?,
            ExprKind::Fn { head, binder, body } => self.list(
                vec![head.clone(), binder.clone(), self.expr(body)?],
                pos,
            ),
            ExprKind::Match {
                head,
                scrutinee,
                arms,
            } => {
                let mut out = vec![head.clone(), self.expr(scrutinee)?];
                for arm in arms {
                    out.push(self.match_arm(arm)?);
                }
                self.list(out, pos)
            }
            ExprKind::Mark {
                head,
                marker,
                body,
            } => self.list(
                vec![head.clone(), marker.clone(), self.expr(body)?],
                pos,
            ),
            ExprKind::Form { head, args } => {
                let mut out = vec![head.clone()];
                for a in args {
                    out.push(self.expr(a)?);
                }
                self.list(out, pos)
            }
            ExprKind::App(items) => {
                let walked = items
                    .iter()
                    .map(|i| self.expr(i))
                    .collect::<Result<Vec<_>, _>>()?;
                self.list(walked, pos)
            }
            ExprKind::Passthrough(s) => s.clone(),
        })
    }

    fn match_arm(&self, arm: &MatchArm) -> Result<Sexp, Error> {
        match arm {
            MatchArm::Arm { pattern, body, pos } => {
                Ok(self.list(vec![pattern.clone(), self.expr(body)?], *pos))
            }
            MatchArm::ExprOnly(e) => self.expr(e),
        }
    }

    fn cond_core(&self, arms: &[CondArm], pos: usize) -> Result<Sexp, Error> {
        let Some((last, rest)) = arms.split_last() else {
            unreachable!("parser requires at least one test and else");
        };
        let CondArm::Else { body, .. } = last else {
            unreachable!("parser requires a final else");
        };
        let mut acc = self.expr(body)?;
        for arm in rest.iter().rev() {
            let CondArm::Branch { test, body, pos: ap } = arm else {
                unreachable!("else only at the end");
            };
            acc = self.list(
                vec![
                    self.atom("if", *ap),
                    self.expr(test)?,
                    self.expr(body)?,
                    acc,
                ],
                *ap,
            );
        }
        if let Sexp::List(items, _) = &acc {
            Ok(Sexp::List(items.clone(), pos))
        } else {
            Ok(acc)
        }
    }

    /// `(foldl/foldr op init xs)` → marked call to a generated top-level def.
    ///
    /// Phase 5 folds are for a `List` of `Nat` with `Nil` / `Cons`. Marker is
    /// `(foldl op)` / `(foldr op)` so resugar can recover the operator.
    fn fold_expr(
        &self,
        which: &str,
        op: &Expr,
        init: &Expr,
        list: &Expr,
        pos: usize,
    ) -> Result<Sexp, Error> {
        let p = self.fresh_prefix();
        let id = self.fold_id.get();
        self.fold_id.set(id + 1);
        let name = format!("{p}fold{id}");
        let name_atom = self.atom(&name, pos);
        let xs = self.atom("xs", pos);
        let acc = self.atom("acc", pos);
        let x = self.atom("x", pos);
        let rest = self.atom("rest", pos);
        let op_s = self.expr(op)?;
        let init_s = self.expr(init)?;
        let list_s = self.expr(list)?;

        let apply_op = |left: Sexp, right: Sexp| -> Sexp {
            self.list(vec![op_s.clone(), left, right], pos)
        };

        let nil_arm = self.list(
            vec![
                self.list(vec![self.atom("Nil", pos)], pos),
                acc.clone(),
            ],
            pos,
        );
        let step = match which {
            "foldl" => self.list(
                vec![
                    name_atom.clone(),
                    rest.clone(),
                    apply_op(acc.clone(), x.clone()),
                ],
                pos,
            ),
            _ => apply_op(
                x.clone(),
                self.list(
                    vec![name_atom.clone(), rest.clone(), acc.clone()],
                    pos,
                ),
            ),
        };
        let cons_arm = self.list(
            vec![
                self.list(vec![self.atom("Cons", pos), x, rest], pos),
                step,
            ],
            pos,
        );
        let body = self.list(
            vec![self.atom("match", pos), xs.clone(), nil_arm, cons_arm],
            pos,
        );
        let head = self.list(
            vec![
                name_atom.clone(),
                self.list(vec![xs, self.atom("List", pos)], pos),
                self.list(vec![acc, self.atom("Nat", pos)], pos),
            ],
            pos,
        );
        let def = self.list(
            vec![
                self.atom("def", pos),
                head,
                self.atom("Nat", pos),
                body,
            ],
            pos,
        );
        self.helpers.borrow_mut().push(def);

        let call = self.list(vec![name_atom, list_s, init_s], pos);
        let marker = self.list(vec![self.atom(which, pos), op_s], pos);
        Ok(self.marked(marker, call, pos))
    }

    fn cmp(&self, word: &str, a: Sexp, b: Sexp, pos: usize) -> Sexp {
        let lt = match word.chars().last() {
            Some('u') => "<u",
            Some('s') => "<s",
            _ => "<",
        };
        let not_eq = |inner: Sexp| {
            self.list(
                vec![self.atom("==", pos), inner, self.atom("false", pos)],
                pos,
            )
        };
        let lt_ab = |x: Sexp, y: Sexp| self.list(vec![self.atom(lt, pos), x, y], pos);
        match word.trim_end_matches(['u', 's']) {
            ">" => lt_ab(b, a),
            "<=" => not_eq(lt_ab(b, a)),
            ">=" => not_eq(lt_ab(a, b)),
            _ => not_eq(self.list(vec![self.atom("==", pos), a, b], pos)),
        }
    }
}

/// `(top k e1 … en)` → marked selection network; result is `(vec …)` of the k largest (increasing).
///
/// Dead `min` outputs are omitted (B3): only `max` is bound, so losers are consumed mid-network.
fn top_network(k: usize, args: &[Sexp], pos: usize, fresh: &str) -> Sexp {
    let n = args.len();
    assert!(k >= 1 && k <= n);
    let planned = plan::plan_top_k(n, k);

    let atom = |text: &str| Sexp::Atom(text.to_string(), pos);
    let list = |items: Vec<Sexp>| Sexp::List(items, pos);
    let name = |channel: usize, version: usize| atom(&format!("{fresh}{channel}_{version}"));

    let mut bindings: Vec<(Sexp, Sexp)> = Vec::new();
    for (channel, arg) in args.iter().enumerate() {
        bindings.push((name(channel, 0), arg.clone()));
    }
    for step in &planned.compares {
        let a = name(step.small, step.small_in);
        let b = name(step.large, step.large_in);
        let max = list(vec![atom("max"), a.clone(), b.clone()]);
        if step.keep_min {
            let min = list(vec![atom("min"), a, b]);
            let value = list(vec![atom("pair"), min, max]);
            let pat = list(vec![
                name(step.small, step.small_out),
                name(step.large, step.large_out),
            ]);
            bindings.push((pat, value));
        } else {
            bindings.push((name(step.large, step.large_out), max));
        }
    }

    let base = n - k;
    let body = if k == 1 {
        name(n - 1, planned.final_version[n - 1])
    } else {
        list(
            [atom("vec")]
                .into_iter()
                .chain(
                    (base..n).map(|channel| name(channel, planned.final_version[channel])),
                )
                .collect(),
        )
    };

    let core = bindings.into_iter().rev().fold(body, |body, (pattern, value)| {
        list(vec![atom("let"), list(vec![pattern, value]), body])
    });
    list(vec![
        atom("mark"),
        list(vec![atom("top"), atom(&k.to_string()), atom(&n.to_string())]),
        core,
    ])
}

/// `(sort e1 … en)` → marked nested `let`s of `(pair (min …) (max …))`.
fn sort_network(args: &[Sexp], pos: usize, fresh: &str) -> Sexp {
    let n = args.len();
    assert!(n >= 1, "the sugar parser checks that `sort` has an argument");
    let net = network::generate(n);
    debug_assert!(net.channels().iter().copied().eq(0..n), "generate numbers channels from 0");

    let atom = |text: &str| Sexp::Atom(text.to_string(), pos);
    let list = |items: Vec<Sexp>| Sexp::List(items, pos);
    let name = |channel: usize, version: usize| atom(&format!("{fresh}{channel}_{version}"));

    let mut bindings: Vec<(Sexp, Sexp)> = Vec::new();
    for (channel, arg) in args.iter().enumerate() {
        bindings.push((name(channel, 0), arg.clone()));
    }
    let mut version = vec![0; n];
    for layer in net.layers() {
        for pair in layer.pairs() {
            let (s, l) = (pair.small, pair.large);
            let (a, b) = (name(s, version[s]), name(l, version[l]));
            let compare = |op: &str| list(vec![atom(op), a.clone(), b.clone()]);
            let value = list(vec![atom("pair"), compare("min"), compare("max")]);
            version[s] += 1;
            version[l] += 1;
            bindings.push((list(vec![name(s, version[s]), name(l, version[l])]), value));
        }
    }

    let body = list(
        [atom("vec")]
            .into_iter()
            .chain((0..n).map(|channel| name(channel, version[channel])))
            .collect(),
    );

    let core = bindings.into_iter().rev().fold(body, |body, (pattern, value)| {
        list(vec![atom("let"), list(vec![pattern, value]), body])
    });
    list(vec![
        atom("mark"),
        list(vec![atom("sort"), atom(&n.to_string())]),
        core,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use sexp::{self, Fresh};

    fn show_desugared_expr(src: &str) -> String {
        let wrapped = format!("(def (main) Nat {src})");
        let (_, sexps) = crate::from_src(&wrapped).unwrap();
        let Sexp::List(items, _) = sexps.last().unwrap() else {
            panic!("expected a def list");
        };
        items[3].to_string()
    }

    #[test]
    fn multi_bind_let_desugars() {
        assert_eq!(
            show_desugared_expr("(let ((x 1) (y 2)) (+ x y))"),
            "(mark (multi-let) (let (x 1) (let (y 2) (+ x y))))"
        );
        assert_eq!(
            show_desugared_expr("(let ((a b) (pair 1 2)) a)"),
            "(let ((a b) (pair 1 2)) a)"
        );
    }

    #[test]
    fn derived_ops_desugar() {
        assert_eq!(show_desugared_expr("(> a b)"), "(mark (>) (< b a))");
        assert_eq!(show_desugared_expr("(not p)"), "(mark (not) (== p false))");
        assert_eq!(
            show_desugared_expr("(!= a b)"),
            "(mark (!=) (== (== a b) false))"
        );
    }

    #[test]
    fn cond_desugars_to_ifs() {
        assert_eq!(
            show_desugared_expr("(cond ((< a b) a) (else b))"),
            "(mark (cond) (if (< a b) a b))"
        );
        assert_eq!(
            show_desugared_expr("(cond ((< a 0) 0) ((< a 1) 1) (else 2))"),
            "(mark (cond) (if (< a 0) 0 (if (< a 1) 1 2)))"
        );
    }

    #[test]
    fn identity_on_core_fib() {
        let src = "
            (def (fib (n Nat)) Nat
              (match n
                (0 0)
                (1 1)
                (n (+ (fib (- n 1)) (fib (- n 2))))))
            (def (main) Nat (fib 10))
        ";
        let fresh = Fresh::from_src(src);
        let original = sexp::read(src).unwrap();
        let module = sugar::parse(src).unwrap();
        let out = desugar(&module, &fresh).unwrap();
        assert_eq!(out, original);
    }

    #[test]
    fn nullary_ctor_desugars() {
        let src = "
            (data List (Nil) (Cons Nat List))
            (def (main) List (Nil))
        ";
        let (_, sexps) = crate::from_src(src).unwrap();
        let Sexp::List(items, _) = sexps.last().unwrap() else {
            panic!("expected def");
        };
        assert_eq!(items[3].to_string(), "(mark (nullary Nil) Nil)");
    }

    #[test]
    fn identity_on_core_only_programs() {
        {
            let name = "sieve.sexpr";
            let path = format!("{}/../../programs/{name}", env!("CARGO_MANIFEST_DIR"));
            let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
            let fresh = Fresh::from_src(&src);
            let original = sexp::read(&src).unwrap();
            let module = sugar::parse(&src).unwrap();
            assert_eq!(
                desugar(&module, &fresh).unwrap(),
                original,
                "{name} should be core-only"
            );
        }
    }

    #[test]
    fn two_values_use_one_comparator() {
        let args = [
            Sexp::Atom("a".into(), 0),
            Sexp::List(
                vec![Sexp::Atom("f".into(), 0), Sexp::Atom("b".into(), 0)],
                0,
            ),
        ];
        let expanded = sort_network(&args, 0, "c");
        assert_eq!(
            expanded.to_string(),
            "(mark (sort 2) (let (c0_0 a) (let (c1_0 (f b)) \
             (let ((c0_1 c1_1) (pair (min c0_0 c1_0) (max c0_0 c1_0))) (vec c0_1 c1_1)))))"
        );
    }
}
