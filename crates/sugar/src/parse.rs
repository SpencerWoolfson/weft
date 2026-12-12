//! S-expressions → main-language tree (`proposals/done/sugar-layer.md` Phase 4).

use sexp::deep;
use sexp::{self, Error, Sexp, line_col};

use crate::ast::{Binding, CondArm, Expr, ExprKind, Item, MatchArm, Module};
use crate::words::{is_core_head, is_derived_cmp};

/// Reads `src` and builds a main-language [`Module`].
pub fn parse(src: &str) -> Result<Module, Error> {
    let sexps = sexp::read(src)?;
    parse_sexps(src, &sexps)
}

/// Lifts already-read S-expressions into a [`Module`].
pub fn parse_sexps(src: &str, sexps: &[Sexp]) -> Result<Module, Error> {
    let nullary = nullary_ctors(sexps);
    let ctx = Ctx { src, nullary };
    let items = sexps.iter().map(|s| ctx.top(s)).collect::<Result<Vec<_>, _>>()?;
    Ok(Module { items })
}

fn head_word(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::List(items, _) => match items.first() {
            Some(Sexp::Atom(word, _)) => Some(word),
            _ => None,
        },
        Sexp::Atom(..) | Sexp::Str(..) => None,
    }
}

/// Nullary constructors from `data` headers: `(Ctor)` with no field types.
fn nullary_ctors(sexps: &[Sexp]) -> Vec<String> {
    let mut out = Vec::new();
    for s in sexps {
        if head_word(s) != Some("data") {
            continue;
        }
        let Sexp::List(items, _) = s else { continue };
        for c in items.iter().skip(2) {
            if let Sexp::List(parts, _) = c
                && parts.len() == 1
                && let Sexp::Atom(name, _) = &parts[0]
            {
                out.push(name.clone());
            }
        }
    }
    out
}

struct Ctx<'a> {
    src: &'a str,
    nullary: Vec<String>,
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
        match s {
            Sexp::Atom(text, pos) => Ok(Expr {
                kind: ExprKind::Atom(text.clone()),
                pos: *pos,
            }),
            Sexp::Str(text, pos) => Ok(Expr {
                kind: ExprKind::Str(text.clone()),
                pos: *pos,
            }),
            Sexp::List(items, pos) => {
                if items.is_empty() {
                    return Ok(Expr {
                        kind: ExprKind::App(vec![]),
                        pos: *pos,
                    });
                }
                if let Some(Sexp::Atom(word, _)) = items.first() {
                    if let Some(out) = self.sugar_form(word, items, *pos)? {
                        return Ok(out);
                    }
                    if self.nullary.contains(word) && items.len() == 1 {
                        return Ok(Expr {
                            kind: ExprKind::Nullary(word.clone()),
                            pos: *pos,
                        });
                    }
                }
                let args = items.iter().map(|i| self.expr(i)).collect::<Result<Vec<_>, _>>()?;
                Ok(Expr {
                    kind: ExprKind::App(args),
                    pos: *pos,
                })
            }
        }
    }

    fn sugar_form(&self, word: &str, items: &[Sexp], pos: usize) -> Result<Option<Expr>, Error> {
        match word {
            "let" => Ok(Some(self.let_form(items, pos)?)),
            "not" => Ok(Some(self.not_form(items, pos)?)),
            w if is_derived_cmp(w) => Ok(Some(self.cmp_form(w, items, pos)?)),
            "sort" => self.sort_form(items, pos),
            "top" => self.top_form(items, pos),
            "cond" => Ok(Some(self.cond_form(items, pos)?)),
            "foldl" | "foldr" => Ok(Some(self.fold_form(word, items, pos)?)),
            "fn" => Ok(Some(self.fn_form(items, pos)?)),
            "match" => Ok(Some(self.match_form(items, pos)?)),
            "mark" => Ok(Some(self.mark_form(items, pos)?)),
            "def" => self.error(pos, "a definition can only appear at the top level"),
            _ if is_core_head(word) => Ok(Some(self.form(items, pos)?)),
            _ => Ok(None),
        }
    }

    fn cond_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() < 2 {
            return self.error(pos, "expected `(cond (test e) … (else e))`");
        }
        let mut arms = Vec::with_capacity(items.len() - 1);
        for (i, arm) in items[1..].iter().enumerate() {
            let last = i + 1 == items.len() - 1;
            arms.push(self.cond_arm(arm, last)?);
        }
        if !matches!(arms.last(), Some(CondArm::Else { .. })) {
            return self.error(pos, "a `cond` must end with `(else e)`");
        }
        if arms.len() < 2 {
            return self.error(pos, "expected at least one test arm before `(else e)`");
        }
        Ok(Expr {
            kind: ExprKind::Cond {
                head: items[0].clone(),
                arms,
            },
            pos,
        })
    }

    fn cond_arm(&self, arm: &Sexp, last: bool) -> Result<CondArm, Error> {
        let Sexp::List(pair, pos) = arm else {
            return self.error(arm.pos(), "expected `(test e)` or `(else e)`");
        };
        if pair.len() != 2 {
            return self.error(*pos, "expected `(test e)` or `(else e)`");
        }
        if let Sexp::Atom(word, _) = &pair[0]
            && word == "else"
        {
            if !last {
                return self.error(*pos, "`else` must be the last arm of `cond`");
            }
            return Ok(CondArm::Else {
                body: self.expr(&pair[1])?,
                pos: *pos,
            });
        }
        if last {
            return self.error(*pos, "a `cond` must end with `(else e)`");
        }
        Ok(CondArm::Branch {
            test: self.expr(&pair[0])?,
            body: self.expr(&pair[1])?,
            pos: *pos,
        })
    }

    fn fold_form(&self, which: &str, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 4 {
            return self.error(pos, format!("expected `({which} op init list)`"));
        }
        Ok(Expr {
            kind: ExprKind::Fold {
                head: items[0].clone(),
                which: which.to_string(),
                op: Box::new(self.expr(&items[1])?),
                init: Box::new(self.expr(&items[2])?),
                list: Box::new(self.expr(&items[3])?),
            },
            pos,
        })
    }

    fn form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        let args = items[1..]
            .iter()
            .map(|i| self.expr(i))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Expr {
            kind: ExprKind::Form {
                head: items[0].clone(),
                args,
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

    fn mark_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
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

    fn match_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() < 3 {
            return Ok(Expr {
                kind: ExprKind::Passthrough(Sexp::List(items.to_vec(), pos)),
                pos,
            });
        }
        let scrutinee = Box::new(self.expr(&items[1])?);
        let mut arms = Vec::with_capacity(items.len() - 2);
        for arm in &items[2..] {
            arms.push(self.match_arm(arm)?);
        }
        Ok(Expr {
            kind: ExprKind::Match {
                head: items[0].clone(),
                scrutinee,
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

    fn not_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 2 {
            return self.error(pos, "expected `(not e)`");
        }
        Ok(Expr {
            kind: ExprKind::Not(Box::new(self.expr(&items[1])?)),
            pos,
        })
    }

    fn cmp_form(&self, word: &str, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 3 {
            return self.error(pos, format!("expected `({word} e e)`"));
        }
        Ok(Expr {
            kind: ExprKind::Cmp {
                op: word.to_string(),
                left: Box::new(self.expr(&items[1])?),
                right: Box::new(self.expr(&items[2])?),
            },
            pos,
        })
    }

    fn top_form(&self, items: &[Sexp], pos: usize) -> Result<Option<Expr>, Error> {
        if items.len() < 3 {
            return self.error(pos, "expected `(top k v)` or `(top k e1 … en)`");
        }
        let k = match &items[1] {
            Sexp::Atom(text, _) => match text.parse::<u32>() {
                Ok(k) => k,
                Err(_) => {
                    return self.error(pos, "expected a literal `k` in `(top k v)` / `(top k e1 … en)`")
                }
            },
            _ => {
                return self.error(pos, "expected a literal `k` in `(top k v)` / `(top k e1 … en)`")
            }
        };
        if k == 0 {
            return self.error(pos, "expected k ≥ 1 in `(top k …)`");
        }
        // `(top k v)` — deferred, like `(sort v)`. Multi-arg needs at least two values.
        if items.len() == 3 {
            return Ok(Some(Expr {
                kind: ExprKind::TopVec {
                    k,
                    head: items[0].clone(),
                    value: Box::new(self.expr(&items[2])?),
                },
                pos,
            }));
        }
        let args = items[2..]
            .iter()
            .map(|a| self.expr(a))
            .collect::<Result<Vec<_>, _>>()?;
        if args.len() < k as usize {
            return self.error(pos, "top-k needs at least k value arguments");
        }
        Ok(Some(Expr {
            kind: ExprKind::Top { k, args },
            pos,
        }))
    }

    fn sort_form(&self, items: &[Sexp], pos: usize) -> Result<Option<Expr>, Error> {
        match items.len() {
            0 | 1 => self.error(pos, "expected `(sort v)` or `(sort e e ...)`"),
            2 => Ok(Some(Expr {
                kind: ExprKind::SortVec {
                    head: items[0].clone(),
                    value: Box::new(self.expr(&items[1])?),
                },
                pos,
            })),
            _ => {
                let args = items[1..]
                    .iter()
                    .map(|a| self.expr(a))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Some(Expr {
                    kind: ExprKind::Sort {
                        head: items[0].clone(),
                        args,
                    },
                    pos,
                }))
            }
        }
    }

    fn let_form(&self, items: &[Sexp], pos: usize) -> Result<Expr, Error> {
        if items.len() != 3 {
            return self.error(
                pos,
                "expected `(let (x e) e), (let ((x y) e) e), or (let ((x e) (y e) …) e)`",
            );
        }
        let body = self.expr(&items[2])?;
        if let Sexp::List(bindings, _) = &items[1]
            && !bindings.is_empty()
            && bindings.iter().all(is_binding)
            && !(bindings.len() == 2 && is_pair_pattern(&bindings[0]))
        {
            let mut out = Vec::with_capacity(bindings.len());
            for b in bindings {
                let Sexp::List(pair, bpos) = b else { unreachable!("is_binding") };
                let (quantity, pair) = split_quantity(pair);
                out.push(Binding {
                    quantity,
                    pattern: pair[0].clone(),
                    value: self.expr(&pair[1])?,
                    pos: *bpos,
                });
            }
            return Ok(Expr {
                kind: ExprKind::MultiLet {
                    head: items[0].clone(),
                    bindings: out,
                    body: Box::new(body),
                },
                pos,
            });
        }
        let Sexp::List(binding, bpos) = &items[1] else {
            return self.error(items[1].pos(), "expected `(x e)` or `(q x e)`");
        };
        if binding.len() != 2 && binding.len() != 3 {
            return self.error(items[1].pos(), "expected `(x e)` or `(q x e)`");
        }
        let (quantity, binding) = split_quantity(binding);
        Ok(Expr {
            kind: ExprKind::Let {
                head: items[0].clone(),
                quantity: quantity.map(Box::new),
                pattern: binding[0].clone(),
                value: Box::new(self.expr(&binding[1])?),
                body: Box::new(body),
                binding_pos: *bpos,
            },
            pos,
        })
    }
}

// One binding of a multi-bind `let`: `(x e)`, `((x y) e)`, or either with a quantity first.
fn is_binding(s: &Sexp) -> bool {
    match s {
        Sexp::List(items, _) if items.len() == 2 => {
            matches!(&items[0], Sexp::Atom(..)) || is_pair_pattern(&items[0])
        }
        Sexp::List(items, _) if items.len() == 3 => {
            matches!(&items[0], Sexp::Atom(..)) && (matches!(&items[1], Sexp::Atom(..)) || is_pair_pattern(&items[1]))
        }
        _ => false,
    }
}

// A binding `(q x e)` has its quantity first; `(x e)` has none. Returns the quantity and the rest.
fn split_quantity(binding: &[Sexp]) -> (Option<Sexp>, &[Sexp]) {
    match binding {
        [q, rest @ ..] if binding.len() == 3 => (Some(q.clone()), rest),
        _ => (None, binding),
    }
}

fn is_pair_pattern(s: &Sexp) -> bool {
    match s {
        Sexp::List(items, _) if items.len() == 2 => items.iter().all(|i| match i {
            Sexp::Atom(word, _) => word == "_" || !word.starts_with(|c: char| c.is_ascii_digit()),
            _ => false,
        }),
        _ => false,
    }
}
