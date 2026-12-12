//! Print main-language trees as S-expressions (`proposals/done/sugar-layer.md` Phase 4).

use std::fmt;

use crate::ast::{Expr, ExprKind, Item, MatchArm, Module};

impl fmt::Display for Module {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, item) in self.items.iter().enumerate() {
            if i > 0 {
                writeln!(f)?;
            }
            write!(f, "{item}")?;
        }
        Ok(())
    }
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Item::Def {
                head,
                params,
                result,
                body,
                ..
            } => write!(f, "({head} {params} {result} {body})"),
            Item::Data { raw } | Item::Other(raw) => write!(f, "{raw}"),
            Item::Mark { marker, body, .. } => write!(f, "(mark {marker} {body})"),
        }
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ExprKind::Atom(text) => write!(f, "{text}"),
            ExprKind::Str(text) => write!(f, "{}", sexp::quote(text)),
            ExprKind::Not(e) => write!(f, "(not {e})"),
            ExprKind::Cmp { op, left, right } => write!(f, "({op} {left} {right})"),
            ExprKind::MultiLet { bindings, body, .. } => {
                write!(f, "(let (")?;
                for (i, b) in bindings.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    match &b.quantity {
                        Some(q) => write!(f, "({q} {} {})", b.pattern, b.value)?,
                        None => write!(f, "({} {})", b.pattern, b.value)?,
                    }
                }
                write!(f, ") {body})")
            }
            ExprKind::Let {
                quantity: Some(q),
                pattern,
                value,
                body,
                ..
            } => write!(f, "(let ({q} {pattern} {value}) {body})"),
            ExprKind::Let {
                pattern,
                value,
                body,
                ..
            } => write!(f, "(let ({pattern} {value}) {body})"),
            ExprKind::Sort { args, .. } => {
                write!(f, "(sort")?;
                for a in args {
                    write!(f, " {a}")?;
                }
                write!(f, ")")
            }
            ExprKind::TopVec { k, value, .. } => write!(f, "(top {k} {value})"),
            ExprKind::Top { k, args } => {
                write!(f, "(top {k}")?;
                for a in args {
                    write!(f, " {a}")?;
                }
                write!(f, ")")
            }
            ExprKind::SortVec { value, .. } => write!(f, "(sort {value})"),
            ExprKind::Nullary(name) => write!(f, "({name})"),
            ExprKind::Cond { arms, .. } => {
                write!(f, "(cond")?;
                for arm in arms {
                    write!(f, " {arm}")?;
                }
                write!(f, ")")
            }
            ExprKind::Fold {
                which,
                op,
                init,
                list,
                ..
            } => write!(f, "({which} {op} {init} {list})"),
            ExprKind::Fn { binder, body, .. } => write!(f, "(fn {binder} {body})"),
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                write!(f, "(match {scrutinee}")?;
                for arm in arms {
                    write!(f, " {arm}")?;
                }
                write!(f, ")")
            }
            ExprKind::Mark { marker, body, .. } => write!(f, "(mark {marker} {body})"),
            ExprKind::Form { head, args } => {
                write!(f, "({head}")?;
                for a in args {
                    write!(f, " {a}")?;
                }
                write!(f, ")")
            }
            ExprKind::App(items) => {
                write!(f, "(")?;
                for (i, e) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, ")")
            }
            ExprKind::Passthrough(s) => write!(f, "{s}"),
        }
    }
}

impl fmt::Display for MatchArm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MatchArm::Arm { pattern, body, .. } => write!(f, "({pattern} {body})"),
            MatchArm::ExprOnly(e) => write!(f, "{e}"),
        }
    }
}

impl fmt::Display for crate::ast::CondArm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            crate::ast::CondArm::Branch { test, body, .. } => write!(f, "({test} {body})"),
            crate::ast::CondArm::Else { body, .. } => write!(f, "(else {body})"),
        }
    }
}
