//! Main-language tree (`proposals/done/sugar-layer.md` Phase 4).
//!
//! Structure-aware for every form desugar special-cases; `App` covers ordinary applications.
//! Patterns and type annotations stay as [`sexp::Sexp`] until the core parser.

use sexp::Sexp;

/// A main-language program: top-level items in source order.
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub items: Vec<Item>,
}

/// One top-level form.
#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    /// `(def (f …) T e)` — only the body is an expression.
    Def {
        head: Sexp,
        params: Sexp,
        result: Sexp,
        body: Expr,
        pos: usize,
    },
    /// `(data …)` — no expression positions; kept opaque.
    Data { raw: Sexp },
    /// `(mark M item)` at the top level.
    Mark {
        marker: Sexp,
        body: Box<Item>,
        pos: usize,
    },
    /// Anything else at the top level (left unchanged).
    Other(Sexp),
}

/// An expression of the main language.
#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub pos: usize,
}

/// Forms of [`Expr`]. Sugar variants are rewritten by `desugar`; the rest print back as core.
#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Atom(String),
    Str(String),
    /// `(not e)`
    Not(Box<Expr>),
    /// `(> a b)`, `(!= a b)`, `(>u a b)`, …
    Cmp {
        op: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// `(let ((x e1) (y e2) …) body)` — multi-bind sugar.
    MultiLet {
        head: Sexp,
        bindings: Vec<Binding>,
        body: Box<Expr>,
    },
    /// `(let (pat e) body)` — single binding (including pair destructure), or `(let (q pat e) body)`
    /// with a quantity, kept as written (`work/quantities.md` §5).
    Let {
        head: Sexp,
        quantity: Option<Box<Sexp>>, // boxed: rarely present, and keeps `ExprKind` small
        pattern: Sexp,
        value: Box<Expr>,
        body: Box<Expr>,
        binding_pos: usize,
    },
    /// `(sort e1 … en)` with two or more arguments.
    Sort {
        head: Sexp,
        args: Vec<Expr>,
    },
    /// `(top k e1 … en)` — selection network keeping the k largest (parse-time sugar).
    Top {
        k: u32,
        args: Vec<Expr>,
    },
    /// `(top k v)` — deferred until after specialization (vector length from types).
    TopVec {
        k: u32,
        head: Sexp,
        value: Box<Expr>,
    },
    /// `(sort v)` — deferred until after specialization.
    SortVec {
        head: Sexp,
        value: Box<Expr>,
    },
    /// `(Nil)` for a nullary constructor from a `data` header.
    Nullary(String),
    /// `(cond (c1 e1) … (else e))` — nested `if`s.
    Cond {
        head: Sexp,
        arms: Vec<CondArm>,
    },
    /// `(foldl op init xs)` / `(foldr op init xs)` over a `Nil`/`Cons` list.
    Fold {
        head: Sexp,
        /// `"foldl"` or `"foldr"`.
        which: String,
        op: Box<Expr>,
        init: Box<Expr>,
        list: Box<Expr>,
    },
    /// `(fn binder e)` — `head` is the original `fn` atom (position preserved).
    Fn {
        head: Sexp,
        binder: Sexp,
        body: Box<Expr>,
    },
    /// `(match e (pat e) …)`
    Match {
        head: Sexp,
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    /// `(mark M e)`
    Mark {
        head: Sexp,
        marker: Sexp,
        body: Box<Expr>,
    },
    /// Known core head with expression arguments: `(if …)`, `(+ …)`, …
    /// `head` is the original atom so source positions round-trip.
    Form {
        head: Sexp,
        args: Vec<Expr>,
    },
    /// Ordinary application or list: every item is an expression.
    App(Vec<Expr>),
    /// Malformed or opaque form: desugar emits this S-expression unchanged.
    Passthrough(Sexp),
}

/// One arm of `(cond …)`: a test and body, or the final `else` arm.
#[derive(Clone, Debug, PartialEq)]
pub enum CondArm {
    /// `(test e)`
    Branch { test: Expr, body: Expr, pos: usize },
    /// `(else e)` — must be last.
    Else { body: Expr, pos: usize },
}

/// One binding of a multi-bind `let`: pattern and value.
#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub quantity: Option<Sexp>,
    pub pattern: Sexp,
    pub value: Expr,
    pub pos: usize,
}

/// One match arm: `(pat e)`, or a bare expression when the arm is not a pair (passthrough shape).
#[derive(Clone, Debug, PartialEq)]
pub enum MatchArm {
    Arm {
        pattern: Sexp,
        body: Expr,
        pos: usize,
    },
    /// Whole arm is one expression (malformed or unusual shape kept for round-trip).
    ExprOnly(Expr),
}

impl Expr {
    pub fn atom(text: impl Into<String>, pos: usize) -> Self {
        Self {
            kind: ExprKind::Atom(text.into()),
            pos,
        }
    }
}
