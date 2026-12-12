//! Core S-expressions with markers → main-language tree (`proposals/done/sugar-layer.md` Phase 5).
//!
//! Inverse of [`crate::desugar`]: `resugar(desugar(p))` recovers `p` up to source layout.
//! Sugar expansions are recognized by their markers (`(not)`, `(>)`, `(multi-let)`, …).
//! Other `(mark M e)` forms and unmarked core stay as ordinary sugar forms.

use sexp::deep;
use sexp::{Error, Sexp, line_col};
use sugar::words::is_derived_cmp;
use sugar::{Binding, CondArm, Expr, ExprKind, Item, MatchArm, Module};

/// Rebuild a main-language [`Module`] from core S-expressions (after desugar).
pub fn resugar(src: &str, sexps: &[Sexp]) -> Result<Module, Error> {
    let ctx = Ctx { src };
    let items = sexps.iter().map(|s| ctx.top(s)).collect::<Result<Vec<_>, _>>()?;
    Ok(Module { items })
}

struct Ctx<'a> {
    src: &'a str,
}

impl Ctx<'_> {
    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    fn top(&self, s: &Sexp) -> Result<Item, Error> {
        match head_word(s) {
            Some("mark") => {
                let Sexp::List(items, pos) = s else { unreachable!() };
                if items.len() != 3 {
                    return Ok(Item::Other(s.clone()));
                }
                // Definition-level mark (not an expression sugar marker).
                Ok(Item::Mark {
                    marker: items[1].clone(),
                    body: Box::new(self.top(&items[2])?),
                    pos: *pos,
                })
            }
            Some("def") => self.def(s),
            Some("data" | "struct") => Ok(Item::Data { raw: s.clone() }),
            _ => Ok(Item::Other(s.clone())),
        }
    }

    fn def(&self, s: &Sexp) -> Result<Item, Error> {
        let Sexp::List(items, pos) = s else { unreachable!() };
        if items.len() != 4 {
            return Ok(Item::Other(s.clone()));
        }
        Ok(Item::Def {
            head: items[0].clone(),
            params: items[1].clone(),
            result: items[2].clone(),
            body: self.expr(&items[3])?,
            pos: *pos,
        })
    }

    fn expr(&self, s: &Sexp) -> Result<Expr, Error> {
        deep(|| self.expr_node(s))
    }

    fn expr_node(&self, s: &Sexp) -> Result<Expr, Error> {
        if let Some(e) = self.sugar_mark(s)? {
            return Ok(e);
        }
        match s {
            Sexp::Atom(text, pos) => Ok(Expr {
                kind: ExprKind::Atom(text.clone()),
                pos: *pos,
            }),
            Sexp::Str(text, pos) => Ok(Expr {
                kind: ExprKind::Str(text.clone()),
                pos: *pos,
            }),
            Sexp::List(items, pos) if items.is_empty() => Ok(Expr {
                kind: ExprKind::App(vec![]),
                pos: *pos,
            }),
            Sexp::List(items, pos) => {
                if let Some(Sexp::Atom(word, _)) = items.first() {
                    match word.as_str() {
                        "let" => return self.let_form(items, *pos),
                        "fn" => return self.fn_form(items, *pos),
                        "match" => return self.match_form(items, *pos),
                        "mark" => return self.user_mark(items, *pos),
                        "sort" if items.len() == 2 => {
                            return Ok(Expr {
                                kind: ExprKind::SortVec {
                                    head: items[0].clone(),
                                    value: Box::new(self.expr(&items[1])?),
                                },
                                pos: *pos,
                            });
                        }
                        "top" if items.len() == 3 => {
                            let k = match &items[1] {
                                Sexp::Atom(text, _) => text.parse::<u32>().ok(),
                                _ => None,
                            }
                            .filter(|k| *k >= 1)
                            .ok_or_else(|| {
                                let (line, col) = line_col(self.src, *pos);
                                Error(format!("{line}:{col}: expected `(top k v)` with literal k ≥ 1"))
                            })?;
                            return Ok(Expr {
                                kind: ExprKind::TopVec {
                                    k,
                                    head: items[0].clone(),
                                    value: Box::new(self.expr(&items[2])?),
                                },
                                pos: *pos,
                            });
                        }
                        _ if sugar::is_core_head(word) => {
                            let args = items[1..]
                                .iter()
                                .map(|i| self.expr(i))
                                .collect::<Result<Vec<_>, _>>()?;
                            return Ok(Expr {
                                kind: ExprKind::Form {
                                    head: items[0].clone(),
                                    args,
                                },
                                pos: *pos,
                            });
                        }
                        _ => {}
                    }
                }
                let walked = items
                    .iter()
                    .map(|i| self.expr(i))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Expr {
                    kind: ExprKind::App(walked),
                    pos: *pos,
                })
            }
        }
    }

    /// Recognize `(mark M core)` expansions produced by desugar.
    fn sugar_mark(&self, s: &Sexp) -> Result<Option<Expr>, Error> {
        let Sexp::List(items, pos) = s else { return Ok(None) };
        if items.len() != 3 || head_atom(&items[0]) != Some("mark") {
            return Ok(None);
        }
        let marker = &items[1];
        let core = &items[2];
        let Some(tag) = mark_tag(marker) else {
            return Ok(None);
        };
        let pos = *pos;
        Ok(Some(match tag {
            "not" => {
                let inner = peel_eq_false(core).map_err(|_| {
                    let (line, col) = line_col(self.src, pos);
                    Error(format!("{line}:{col}: bad `(mark (not) …)` shape"))
                })?;
                Expr {
                    kind: ExprKind::Not(Box::new(self.expr(inner)?)),
                    pos,
                }
            }
            op if is_derived_cmp(op) => Expr {
                kind: self.resugar_cmp(op, core, pos)?,
                pos,
            },
            "multi-let" => self.resugar_multi_let(core, pos)?,
            "nullary" => {
                let name = mark_nullary_name(marker).ok_or_else(|| {
                    let (line, col) = line_col(self.src, pos);
                    Error(format!("{line}:{col}: bad `(mark (nullary Name) …)`"))
                })?;
                Expr {
                    kind: ExprKind::Nullary(name.to_string()),
                    pos,
                }
            }
            "cond" => self.resugar_cond(core, pos)?,
            "foldl" | "foldr" => self.resugar_fold(tag, marker, core, pos)?,
            "sort" => self.resugar_sort(marker, core, pos)?,
            "top" => self.resugar_top(marker, core, pos)?,
            _ => return Ok(None),
        }))
    }

    fn resugar_cmp(&self, op: &str, core: &Sexp, pos: usize) -> Result<ExprKind, Error> {
        let bad = || {
            let (line, col) = line_col(self.src, pos);
            Error(format!("{line}:{col}: bad `(mark ({op}) …)` shape"))
        };
        let lt = match op.chars().last() {
            Some('u') => "<u",
            Some('s') => "<s",
            _ => "<",
        };
        match op.trim_end_matches(['u', 's']) {
            ">" => {
                let (b, a) = peel_bin(core, lt).map_err(|_| bad())?;
                Ok(ExprKind::Cmp {
                    op: op.to_string(),
                    left: Box::new(self.expr(a)?),
                    right: Box::new(self.expr(b)?),
                })
            }
            "<=" => {
                let inner = peel_eq_false(core).map_err(|_| bad())?;
                let (b, a) = peel_bin(inner, lt).map_err(|_| bad())?;
                Ok(ExprKind::Cmp {
                    op: op.to_string(),
                    left: Box::new(self.expr(a)?),
                    right: Box::new(self.expr(b)?),
                })
            }
            ">=" => {
                let inner = peel_eq_false(core).map_err(|_| bad())?;
                let (a, b) = peel_bin(inner, lt).map_err(|_| bad())?;
                Ok(ExprKind::Cmp {
                    op: op.to_string(),
                    left: Box::new(self.expr(a)?),
                    right: Box::new(self.expr(b)?),
                })
            }
            _ => {
                // `!=`
                let inner = peel_eq_false(core).map_err(|_| bad())?;
                let (a, b) = peel_bin(inner, "==").map_err(|_| bad())?;
                Ok(ExprKind::Cmp {
                    op: op.to_string(),
                    left: Box::new(self.expr(a)?),
                    right: Box::new(self.expr(b)?),
                })
            }
        }
    }

    fn resugar_sort(&self, marker: &Sexp, core: &Sexp, pos: usize) -> Result<Expr, Error> {
        let n = match marker {
            Sexp::List(items, _) if items.len() == 2 && head_atom(&items[0]) == Some("sort") => {
                match &items[1] {
                    Sexp::Atom(text, _) => text.parse::<usize>().ok(),
                    _ => None,
                }
            }
            _ => None,
        }
        .ok_or_else(|| {
            let (line, col) = line_col(self.src, pos);
            Error(format!("{line}:{col}: bad `(mark (sort n) …)`"))
        })?;
        let mut args = Vec::with_capacity(n);
        let mut cur = core;
        for _ in 0..n {
            let Sexp::List(items, _) = cur else {
                return self.error(pos, "bad `(mark (sort n) …)` arg bindings");
            };
            if head_atom(&items[0]) != Some("let") || items.len() != 3 {
                return self.error(pos, "bad `(mark (sort n) …)` arg bindings");
            }
            let Sexp::List(pair, _) = &items[1] else {
                return self.error(pos, "bad `(mark (sort n) …)` arg bindings");
            };
            if pair.len() != 2 || !matches!(&pair[0], Sexp::Atom(..)) {
                return self.error(pos, "bad `(mark (sort n) …)` arg bindings");
            }
            args.push(self.expr(&pair[1])?);
            cur = &items[2];
        }
        Ok(Expr {
            kind: ExprKind::Sort {
                head: Sexp::Atom("sort".into(), pos),
                args,
            },
            pos,
        })
    }

    fn resugar_top(&self, marker: &Sexp, core: &Sexp, pos: usize) -> Result<Expr, Error> {
        let (k, n) = match marker {
            Sexp::List(items, _) if items.len() == 3 && head_atom(&items[0]) == Some("top") => {
                match (&items[1], &items[2]) {
                    (Sexp::Atom(k, _), Sexp::Atom(n, _)) => {
                        match (k.parse::<u32>(), n.parse::<usize>()) {
                            (Ok(k), Ok(n)) if k >= 1 => Some((k, n)),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
        .ok_or_else(|| {
            let (line, col) = line_col(self.src, pos);
            Error(format!("{line}:{col}: bad `(mark (top k n) …)`"))
        })?;
        let mut args = Vec::with_capacity(n);
        let mut cur = core;
        for _ in 0..n {
            let Sexp::List(items, _) = cur else {
                return self.error(pos, "bad `(mark (top k n) …)` arg bindings");
            };
            if head_atom(&items[0]) != Some("let") || items.len() != 3 {
                return self.error(pos, "bad `(mark (top k n) …)` arg bindings");
            }
            let Sexp::List(pair, _) = &items[1] else {
                return self.error(pos, "bad `(mark (top k n) …)` arg bindings");
            };
            // Input bindings are `(let (c_0 e) …)`; B3 may also bind a lone max name mid-network.
            if pair.len() != 2 || !matches!(&pair[0], Sexp::Atom(..)) {
                return self.error(pos, "bad `(mark (top k n) …)` arg bindings");
            }
            args.push(self.expr(&pair[1])?);
            cur = &items[2];
        }
        Ok(Expr {
            kind: ExprKind::Top { k, args },
            pos,
        })
    }

    fn resugar_multi_let(&self, core: &Sexp, pos: usize) -> Result<Expr, Error> {
        let mut bindings = Vec::new();
        let mut cur = core;
        let head = match cur {
            Sexp::List(items, _) if head_atom(&items[0]) == Some("let") && items.len() == 3 => {
                items[0].clone()
            }
            _ => {
                return self.error(pos, "bad `(mark (multi-let) …)` shape");
            }
        };
        while let Sexp::List(items, _) = cur {
            if head_atom(&items[0]) != Some("let") || items.len() != 3 {
                break;
            }
            let Sexp::List(pair, bpos) = &items[1] else {
                return self.error(pos, "bad `(mark (multi-let) …)` binding");
            };
            if pair.len() != 2 && pair.len() != 3 {
                return self.error(pos, "bad `(mark (multi-let) …)` binding");
            }
            let (quantity, pair) = match &pair[..] {
                [q, rest @ ..] if pair.len() == 3 => (Some(q.clone()), rest),
                _ => (None, &pair[..]),
            };
            // Stop flattening when this looks like a single pair-destructure let that
            // wasn't from multi-bind (multi-bind never has a 2-atom list pattern as the
            // only remaining binding with a non-let body that we can't continue). Always
            // take one binding and continue while the body is another `let`.
            bindings.push(Binding {
                quantity,
                pattern: pair[0].clone(),
                value: self.expr(&pair[1])?,
                pos: *bpos,
            });
            cur = &items[2];
            if head_word(cur) != Some("let") {
                break;
            }
        }
        if bindings.is_empty() {
            return self.error(pos, "bad `(mark (multi-let) …)` shape");
        }
        Ok(Expr {
            kind: ExprKind::MultiLet {
                head,
                bindings,
                body: Box::new(self.expr(cur)?),
            },
            pos,
        })
    }

    fn resugar_cond(&self, core: &Sexp, pos: usize) -> Result<Expr, Error> {
        let mut arms = Vec::new();
        let mut cur = core;
        loop {
            let Sexp::List(items, ap) = cur else {
                return self.error(pos, "bad `(mark (cond) …)` shape");
            };
            if head_atom(&items[0]) != Some("if") || items.len() != 4 {
                // Final else body (not an if).
                arms.push(CondArm::Else {
                    body: self.expr(cur)?,
                    pos: *ap,
                });
                break;
            }
            arms.push(CondArm::Branch {
                test: self.expr(&items[1])?,
                body: self.expr(&items[2])?,
                pos: *ap,
            });
            cur = &items[3];
            if head_word(cur) != Some("if") {
                arms.push(CondArm::Else {
                    body: self.expr(cur)?,
                    pos: cur.pos(),
                });
                break;
            }
        }
        if arms.len() < 2 {
            return self.error(pos, "bad `(mark (cond) …)` shape");
        }
        Ok(Expr {
            kind: ExprKind::Cond {
                head: Sexp::Atom("cond".into(), pos),
                arms,
            },
            pos,
        })
    }

    fn resugar_fold(
        &self,
        which: &str,
        marker: &Sexp,
        core: &Sexp,
        pos: usize,
    ) -> Result<Expr, Error> {
        // Marker `(foldl op)` / `(foldr op)`; core `(name list init)`.
        let op_sexp = match marker {
            Sexp::List(items, _) if items.len() == 2 => &items[1],
            _ => {
                return self.error(pos, format!("bad `(mark ({which} op) …)`"));
            }
        };
        let Sexp::List(call, _) = core else {
            return self.error(pos, format!("bad `(mark ({which} …) …)` call"));
        };
        if call.len() != 3 {
            return self.error(pos, format!("bad `(mark ({which} …) …)` call"));
        }
        Ok(Expr {
            kind: ExprKind::Fold {
                head: Sexp::Atom(which.into(), pos),
                which: which.to_string(),
                op: Box::new(self.expr(op_sexp)?),
                init: Box::new(self.expr(&call[2])?),
                list: Box::new(self.expr(&call[1])?),
            },
            pos,
        })
    }

    fn user_mark(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 3 {
            return Ok(Expr {
                kind: ExprKind::Passthrough(Sexp::List(items.to_vec(), pos)),
                pos,
            });
        }
        Ok(Expr {
            kind: ExprKind::Mark {
                head: items[0].clone(),
                marker: items[1].clone(),
                body: Box::new(self.expr(&items[2])?),
            },
            pos,
        })
    }

    fn let_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 3 {
            return Ok(Expr {
                kind: ExprKind::Passthrough(Sexp::List(items.to_vec(), pos)),
                pos,
            });
        }
        let Sexp::List(binding, bpos) = &items[1] else {
            return self.error(items[1].pos(), "expected `(x e)`");
        };
        if binding.len() != 2 && binding.len() != 3 {
            return self.error(items[1].pos(), "expected `(x e)` or `(q x e)`");
        }
        let (quantity, binding) = match &binding[..] {
            [q, rest @ ..] if binding.len() == 3 => (Some(q.clone()), rest),
            _ => (None, &binding[..]),
        };
        Ok(Expr {
            kind: ExprKind::Let {
                head: items[0].clone(),
                quantity: quantity.map(Box::new),
                pattern: binding[0].clone(),
                value: Box::new(self.expr(&binding[1])?),
                body: Box::new(self.expr(&items[2])?),
                binding_pos: *bpos,
            },
            pos,
        })
    }

    fn fn_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 3 {
            return Ok(Expr {
                kind: ExprKind::Passthrough(Sexp::List(items.to_vec(), pos)),
                pos,
            });
        }
        Ok(Expr {
            kind: ExprKind::Fn {
                head: items[0].clone(),
                binder: items[1].clone(),
                body: Box::new(self.expr(&items[2])?),
            },
            pos,
        })
    }

    fn match_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() < 3 {
            return Ok(Expr {
                kind: ExprKind::Passthrough(Sexp::List(items.to_vec(), pos)),
                pos,
            });
        }
        let mut arms = Vec::with_capacity(items.len() - 2);
        for arm in &items[2..] {
            arms.push(self.match_arm(arm)?);
        }
        Ok(Expr {
            kind: ExprKind::Match {
                head: items[0].clone(),
                scrutinee: Box::new(self.expr(&items[1])?),
                arms,
            },
            pos,
        })
    }

    fn match_arm(&self, arm: &Sexp) -> Result<MatchArm, Error> {
        let Sexp::List(pair, pos) = arm else {
            return Ok(MatchArm::ExprOnly(self.expr(arm)?));
        };
        if pair.len() != 2 {
            return Ok(MatchArm::ExprOnly(self.expr(arm)?));
        }
        Ok(MatchArm::Arm {
            pattern: pair[0].clone(),
            body: self.expr(&pair[1])?,
            pos: *pos,
        })
    }
}

fn head_word(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::List(items, _) => head_atom(items.first()?),
        _ => None,
    }
}

fn head_atom(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::Atom(word, _) => Some(word),
        _ => None,
    }
}

/// Marker shape `(tag)` or `(tag …)`; returns the tag atom.
fn mark_tag(marker: &Sexp) -> Option<&str> {
    match marker {
        Sexp::List(items, _) => head_atom(items.first()?),
        _ => None,
    }
}

fn mark_nullary_name(marker: &Sexp) -> Option<&str> {
    match marker {
        Sexp::List(items, _) if items.len() == 2 && head_atom(&items[0]) == Some("nullary") => {
            head_atom(&items[1])
        }
        _ => None,
    }
}

fn peel_eq_false(s: &Sexp) -> Result<&Sexp, ()> {
    let Sexp::List(items, _) = s else { return Err(()) };
    if items.len() == 3 && head_atom(&items[0]) == Some("==") && head_atom(&items[2]) == Some("false")
    {
        Ok(&items[1])
    } else {
        Err(())
    }
}

fn peel_bin<'a>(s: &'a Sexp, op: &str) -> Result<(&'a Sexp, &'a Sexp), ()> {
    let Sexp::List(items, _) = s else { return Err(()) };
    if items.len() == 3 && head_atom(&items[0]) == Some(op) {
        Ok((&items[1], &items[2]))
    } else {
        Err(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip_expr(src: &str) -> String {
        let wrapped = format!("(def (main) Nat {src})");
        let (_, sexps) = crate::from_src(&wrapped).unwrap();
        let sugar_mod = resugar(&wrapped, &sexps).unwrap();
        let Item::Def { body, .. } = &sugar_mod.items[0] else {
            panic!("def");
        };
        body.to_string()
    }

    #[test]
    fn quantities_survive_desugar_and_resugar() {
        assert_eq!(round_trip_expr("(let (ω x 1) (+ x x))"), "(let (ω x 1) (+ x x))");
        assert_eq!(round_trip_expr("(let ((w x 1) (y 2)) (+ x y))"), "(let ((w x 1) (y 2)) (+ x y))");
        assert_eq!(round_trip_expr("(let (1 (a b) p) a)"), "(let (1 (a b) p) a)");
    }

    #[test]
    fn resugar_derived_ops() {
        assert_eq!(round_trip_expr("(> a b)"), "(> a b)");
        assert_eq!(round_trip_expr("(not p)"), "(not p)");
        assert_eq!(round_trip_expr("(!= a b)"), "(!= a b)");
    }

    #[test]
    fn resugar_multi_let_and_cond() {
        assert_eq!(
            round_trip_expr("(let ((x 1) (y 2)) (+ x y))"),
            "(let ((x 1) (y 2)) (+ x y))"
        );
        assert_eq!(
            round_trip_expr("(cond ((< a b) a) (else b))"),
            "(cond ((< a b) a) (else b))"
        );
    }

    #[test]
    fn resugar_desugar_left_inverse_on_sugared_fib_wrapper() {
        let src = "
            (def (main) Nat
              (let ((a 1) (b 2))
                (cond ((> a b) a) (else b))))
        ";
        let (fresh, sexps) = crate::from_src(src).unwrap();
        let module = resugar(src, &sexps).unwrap();
        let again = crate::desugar(&module, &fresh).unwrap();
        // Positions on generated `if` atoms may differ; the printed core must match.
        let print = |ss: &[Sexp]| ss.iter().map(|s| s.to_string()).collect::<Vec<_>>().join("\n");
        assert_eq!(print(&again), print(&sexps));
        // Sugar print round-trips exactly.
        assert_eq!(module.to_string(), sugar::parse(src).unwrap().to_string());
    }
}
