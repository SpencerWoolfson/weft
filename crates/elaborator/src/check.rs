//! Stage 3, the types: checks that every definition is well typed (runtime-notes §8, "The first
//! compiler").
//!
//! The types are `Nat`, `Bool`, `Array`, `Stream`, functions, pairs and vectors. A definition
//! `(def (f (x A) (y B)) R e)` has type `(-> A (-> B R))`, and one with no parameters has type `R`.
//! All definitions are in scope everywhere, so they can be recursive and refer to each other.
//!
//! **The checker is bidirectional.** `infer` computes an expression's type from its parts, bottom
//! up. `check` checks an expression against a type it is expected to have, and pushes that type
//! into its parts: into a λ's body, both sides of a pair, a `let`'s body, the arms of an `if` or a
//! `match`, and the arguments of a call. So a λ needs no annotation, `(fn x e)`, where its type is
//! known from around it. Every other form is inferred and then compared with the expected type.
//!
//! **Implicit parameters and unification.** A definition's implicit parameters `(? n Nat)` are
//! lengths in its types, such as `(Vec n Nat)`. Inside the definition each is fixed: `Index::Var`.
//! At each use of the definition, each gets a metavariable, `Index::Meta`: an unknown length.
//! Comparing two types then unifies them: it solves a metavariable to make them equal, as
//! `(Vec ?0 Nat)` against `(Vec 3 Nat)` solves `?0` to 3. Every metavariable must be solved by the
//! end of the definition.
//!
//! **A vector of known length is nested pairs.** `(Vec 1 A)` is `A`, and `(Vec k A)` is
//! `(Pair A (Vec k-1 A))`: a definition by recursion on the length, which unfolds once the length
//! is known to be 1, or known to be at least 2. So `(Vec 3 Nat)` and `(Pair Nat (Pair Nat Nat))` are
//! the same type, as they are the same net. Unification compares two vectors' lengths first, and
//! unfolds when that fails. A vector of unknown length against another type, such as
//! `(Vec ?0 Nat)` against `(Pair Nat Nat)`, is solved by counting along the pairs: here `?0` is 2.
//!
//! **Lengths are sums.** A length is a constant plus implicit parameters and metavariables:
//! `(+ n 1)`. Every length is at least 1, so `(Vec (+ n 1) A)` has at least 2 values and unfolds to
//! `(Pair A (Vec n A))`: a definition generic in n can take it apart. Two lengths are unified by
//! cancelling what both sides share, then solving a metavariable left alone on one side:
//! `?0 + 1 = n + 1` gives `?0 = n`, and `?0 + 1 = 4` gives `?0 = 3`. Anything else, such as
//! `?0 + ?1 = 3`, has no single solution, and fails.
//!
//! **A match on a length** `(match n (1 e) … (m e))` is checked arm by arm, each knowing what n
//! is: 1, 2, …, and in the last arm m plus the number of other arms, with m a new length. So a
//! `(Vec n A)` is a single A in the arm for 1, and comes apart in the last arm. Specialization
//! (`specialize.rs`) later decides the match for each length the definition is used at. For that,
//! the checker freezes into ordinary fields the lengths of every use of a definition with implicit
//! parameters, and the length of every `(sort v)`, in terms of the definition's own lengths.
//!
//! Uses are not counted here. A variable used in two arms of a `match` is used once, not twice,
//! because only one arm runs. Lowering makes each arm a definition of its own, so counting on the
//! lowered program, in stage 5, gets this right for free.

use std::collections::HashMap;

use crate::ast::{AdtArm, ArrayForm, Def, Expr, ExprKind, Index, Module, Op, Pattern, Term, Type, WordOp};
use crate::usage::{copyable, default_quantity, use_positions, uses, uses_of_binders};
use lang::{Affine, DataDecl, Quantity, Syntax};
use crate::sexp::{Error, Sexp, line_col};

// Checks every definition in the module, then freezes solved lengths into ordinary fields on the
// tree. src is the text they were parsed from, for error messages. Parameters of `main` must be
// `Stream` or `Lines` plugs (the host rule lives here so `compile` need not repeat it).
pub fn check(src: &str, module: &mut Module) -> Result<(), Error> {
    check_in(src, module, Syntax::Core)
}

/// Like [`check`], with messages that show types, quantities and code in `syntax`, the syntax
/// `src` is written in (`lang::Syntax`).
pub fn check_in(src: &str, module: &mut Module, syntax: Syntax) -> Result<(), Error> {
    let Checked { freezes, findings, shared } = run(src, module, syntax)?;
    if let Some(f) = findings.first() {
        return Err(over_use(src, module, f, syntax));
    }
    let mut shared_by_def: HashMap<String, Vec<String>> = HashMap::new();
    for (def, x) in shared {
        shared_by_def.entry(def).or_default().push(x);
    }
    for (def, freeze) in module.defs.iter_mut().zip(freezes) {
        apply_freeze(&mut def.body, &freeze);
        def.shared = shared_by_def.remove(&def.name).unwrap_or_default();
    }
    Ok(())
}

// The error for a binder used more than its quantity allows (`work/quantities.md` §2): where it is
// used, and how to share it if its type allows.
fn over_use(src: &str, module: &Module, f: &Finding, syntax: Syntax) -> Error {
    let uses = &f.uses;
    let first = uses.first().copied().unwrap_or(f.pos);
    let (line, col) = line_col(src, first);
    let how_much = if f.declared == Affine::Zero { "is used at run time" } else { "is used more than once" };
    let (x, ty) = (&f.binder, f.ty.show(syntax));
    let mut msg = format!("{line}:{col}: `{x}` has quantity {} but {how_much}", syntax.quantity(f.declared));
    for &p in uses {
        let (l, c) = line_col(src, p);
        msg.push_str(&format!("\n  {l}:{c}  `{x}`"));
    }
    // A function-typed parameter of a definition can be shared: callers must then pass a pointer
    // (`work/quantities.md` §4). Anywhere else, a function can't be.
    let is_param = module.defs.iter().any(|d| d.name == f.def && d.params.iter().any(|(p, _)| p == x));
    if f.declared != Affine::Zero {
        let help = match (syntax, copyable(&f.ty, module), matches!(f.ty, Type::Fun(..)) && is_param) {
            (Syntax::Core, true, _) => format!("mark it ω to share it, as `(ω {x} {ty})` or `(let (ω {x} e) …)`"),
            (Syntax::Surface, true, _) => format!("mark it `shared` to share it, as `shared {x}: {ty}` or `let shared {x} = …;`"),
            (Syntax::Core, false, true) => format!(
                "mark it ω to share it, as `(ω {x} {ty})`; callers must then pass a function pointer: a definition, or a fn that uses no local variable"
            ),
            (Syntax::Surface, false, true) => format!(
                "mark it `shared` to share it, as `shared {x}: {ty}`; callers must then pass a function pointer: a definition, or a closure that uses no local variable"
            ),
            (_, false, false) => match type_param_in(&f.ty) {
                Some(a) => format!("`{a}` could be any type, including one that can't be shared; use `{x}` once"),
                None => format!("a {ty} can't be shared; use it once"),
            },
        };
        msg.push_str(&format!("\n  help: {help}"));
    }
    Error(msg)
}

/// A binder used more than its quantity allows: the quantity written on it, or else its type's
/// default (`work/quantities.md` §2–§3). [`check`] rejects the program at the first one; [`census`]
/// lists them all, so the defaults can be judged on real programs.
#[derive(Clone, Debug, PartialEq)]
pub struct Finding {
    pub def: String,
    pub binder: String,
    pub ty: Type,
    pub used: Affine,
    pub declared: Affine,
    pub written: bool, // whether `declared` was written in the source, or is the type's default
    pub pos: usize, // the binder's scope: the expression its uses are counted in
    pub uses: Vec<usize>, // where the scope uses the binder, every branch included
}

/// Type-checks `module` and lists every binder used more than its quantity allows. Leaves the
/// module unchanged.
pub fn census(src: &str, module: &Module) -> Result<Vec<Finding>, Error> {
    Ok(run(src, module, Syntax::Core)?.findings)
}

// What the type check found.
struct Checked {
    freezes: Vec<DefFreeze>,  // the solved lengths, one entry per definition
    findings: Vec<Finding>,   // the binders used more than their quantity allows
    shared: Vec<(String, String)>, // (definition, binder) for each binder a `DUP` may copy
}

// The type check proper: the solved lengths for each definition, and the census of binders.
fn run(src: &str, module: &Module, syntax: Syntax) -> Result<Checked, Error> {
    {
        let mut checker = Checker {
            src,
            syntax,
            module,
            globals: HashMap::new(),
            locals: Vec::new(),
            rigid: Vec::new(),
            values: Vec::new(),
            metas: Vec::new(),
            tmetas: Vec::new(),
            calls: Vec::new(),
            sorts: Vec::new(),
            tops: Vec::new(),
            marks: Vec::new(),
            current: "",
            calling: None,
            bound: Vec::new(),
        };
        for def in &module.defs {
            let scheme = Scheme { implicits: &def.implicits, type_params: &def.type_params, ty: signature(def) };
            if checker.globals.insert(&def.name, scheme).is_some() {
                return checker.error(def.pos, format!("`{}` is defined twice", def.name));
            }
        }
        let mut freezes = Vec::with_capacity(module.defs.len());
        for def in &module.defs {
            freezes.push(checker.def(def)?);
        }
        if let Some(main) = module.defs.iter().find(|d| d.name == "main") {
            check_main_plugs(src, main, &module.datas)?;
        }
        // How much each binder is used, all found in one walk of the definitions.
        let roots: Vec<&Expr> = module.defs.iter().map(|d| &d.body).collect();
        let scopes: Vec<(&str, &Expr)> = checker.bound.iter().map(|b| (b.name, b.scope)).collect();
        let used_all: Vec<Affine> = uses_of_binders(&roots, &scopes);
        let findings = checker
            .bound
            .iter()
            .zip(used_all)
            .filter(|&(b, used)| !used.le(b.declared))
            .map(|(b, used)| Finding {
                def: b.def.to_string(),
                binder: b.name.to_string(),
                ty: b.ty.clone(),
                used,
                declared: b.declared,
                written: b.written,
                pos: b.scope.pos,
                uses: use_positions(b.name, b.scope),
            })
            .collect();
        let shared = checker
            .bound
            .iter()
            .filter(|b| b.declared.allows_copy())
            .map(|b| (b.def.to_string(), b.name.to_string()))
            .collect();
        Ok(Checked { freezes, findings, shared })
    }
}

// Where a binder gets its value, which decides whether ω is allowed on a function type
// (`work/quantities.md` §3, step 4): only where the checker sees every value the binder receives.
#[derive(Clone, Copy)]
enum Source<'a> {
    Param,           // a definition's parameter: each call site is checked
    Let(&'a Expr),   // a `let`: its value is checked
    Lambda,          // a λ's parameter: its callers are unknown
    Other,           // a pair `let`, a match arm, a length: never a pointer
}

// e without the `(mark M …)` wrappers around it.
fn strip_marks(mut e: &Expr) -> &Expr {
    while let ExprKind::Mark(_, inner) = &e.kind {
        e = inner;
    }
    e
}

// The quantity written on parameter x of def, if any.
fn written_quantity<'d>(def: &'d Def, x: &str) -> Option<&'d str> {
    def.param_quantities.iter().find(|(y, _)| y == x).map(|(_, q)| q.as_str())
}

// Whether a binder with this written quantity and type holds a shared function pointer.
fn shares_fn(written: Option<&str>, t: &Type) -> bool {
    matches!(t, Type::Fun(..)) && written.and_then(Affine::parse).is_some_and(Affine::allows_copy)
}

// The parameters of def that share a function, by position.
fn shared_fn_params(def: &Def) -> Vec<(usize, &str)> {
    def.params.iter().enumerate().filter(|(_, (x, t))| shares_fn(written_quantity(def, x), t)).map(|(i, (x, _))| (i, x.as_str())).collect()
}

// A binder seen while checking: its definition, name, type and scope, for the census.
struct Bound<'a> {
    def: &'a str,
    name: &'a str,
    ty: Type,
    scope: &'a Expr,
    declared: Affine,
    written: bool,
}

/// Whether every parameter of `def` can be `main`'s input: a `Stream` or `Lines` plug, or data the
/// host can build from a file (`host::decode`, `work/file-input.md` §4). Used by `check` for
/// `main`, and available to the host so it need not restate the rule.
pub fn main_plugs_ok(def: &Def, datas: &[DataDecl]) -> bool {
    def.params.iter().all(|(_, t)| matches!(t, Type::Stream | Type::Lines) || readable(t, datas, &mut Vec::new()))
}

// Whether `ty` is data a file can hold: numbers, Booleans, strings, tuples, vectors of a known
// length, and enums whose fields are all readable. `seen` holds the enums being looked at, so a
// recursive enum such as `List` is readable when its other fields are.
fn readable<'d>(ty: &Type, datas: &'d [DataDecl], seen: &mut Vec<(&'d str, Vec<Type>)>) -> bool {
    match ty {
        Type::Nat | Type::W32 | Type::Bool | Type::String => true,
        Type::Pair(a, b) => readable(a, datas, seen) && readable(b, datas, seen),
        Type::Vec(n, a) => n.as_lit().is_some() && readable(a, datas, seen),
        Type::Adt(name, args) => {
            let Some(data) = datas.iter().find(|d| &d.name == name) else {
                return false;
            };
            if seen.iter().any(|(n, a)| n == name && a == args) {
                return true;
            }
            seen.push((&data.name, args.clone()));
            let ok = data.ctors.iter().flat_map(|c| &c.fields).all(|f| readable(&f.subst(&data.params, args), datas, seen));
            seen.pop();
            ok
        }
        // Functions can't come from a file; an array or a stream inside data isn't built yet.
        Type::Fun(..) | Type::Array | Type::Stream | Type::Lines | Type::Var(_) | Type::Meta(_) => false,
    }
}

/// Fails unless each of `def`'s parameters can be `main`'s input ([`main_plugs_ok`]).
pub fn check_main_plugs(src: &str, def: &Def, datas: &[DataDecl]) -> Result<(), Error> {
    if main_plugs_ok(def, datas) {
        return Ok(());
    }
    let (line, col) = line_col(src, def.pos);
    Err(Error(format!(
        "{line}:{col}: `main`'s parameters are its input, so each must be a Stream, Lines, or data without functions inside: numbers, Booleans, strings, tuples, vectors of a known length, enums"
    )))
}

// Solved lengths for one definition, keyed by the expression's source position, written after the
// immutable check walk so the AST fields stay ordinary data (no `RefCell`).
struct DefFreeze {
    calls: HashMap<usize, Vec<Index>>,
    sorts: HashMap<usize, Index>,
    tops: HashMap<usize, Index>,
}

fn apply_freeze(e: &mut Expr, freeze: &DefFreeze) {
    lang::deep(|| apply_freeze_node(e, freeze))
}

fn apply_freeze_node(e: &mut Expr, freeze: &DefFreeze) {
    match &mut e.kind {
        ExprKind::Var(_, lengths) => {
            if let Some(ks) = freeze.calls.get(&e.pos) {
                *lengths = ks.clone();
            }
        }
        ExprKind::SortVec(_, length, _) => {
            if let Some(n) = freeze.sorts.get(&e.pos) {
                *length = Some(n.clone());
            }
        }
        ExprKind::TopVec(_, _, length, _) => {
            if let Some(n) = freeze.tops.get(&e.pos) {
                *length = Some(n.clone());
            }
        }
        _ => {}
    }
    for child in e.kind.children_mut() {
        apply_freeze(child, freeze);
    }
}

// The type of a definition: its parameter types, then its result type, as a curried function.
fn signature(def: &Def) -> Type {
    def.params.iter().rev().fold(def.result.clone(), |result, (_, t)| Type::Fun(Box::new(t.clone()), Box::new(result)))
}

// A definition's type and its implicit parameters, which each use replaces with metavariables.
struct Scheme<'a> {
    implicits: &'a [String],
    type_params: &'a [String],
    ty: Type,
}

// A metavariable: its solution once unification finds one, and where it came from, for errors.
#[derive(Clone)]
struct Meta<'a> {
    solution: Option<Index>,
    implicit: &'a str, // the implicit parameter it stands for
    def: &'a str,      // the definition whose use made it
    pos: usize,        // where that use is
}

// Applies f to every length in t.
fn map_indices(t: &Type, f: &mut impl FnMut(&Index) -> Index) -> Type {
    match t {
        Type::Vec(n, a) => Type::Vec(f(n), Box::new(map_indices(a, f))),
        Type::Fun(a, b) => Type::Fun(Box::new(map_indices(a, f)), Box::new(map_indices(b, f))),
        Type::Pair(a, b) => Type::Pair(Box::new(map_indices(a, f)), Box::new(map_indices(b, f))),
        Type::Adt(name, args) => Type::Adt(name.clone(), args.iter().map(|a| map_indices(a, f)).collect()),
        _ => t.clone(),
    }
}

// The first type parameter in t, if any: why a value of t might not be copyable.
fn type_param_in(t: &Type) -> Option<&str> {
    match t {
        Type::Var(a) => Some(a),
        Type::Fun(a, b) | Type::Pair(a, b) => type_param_in(a).or_else(|| type_param_in(b)),
        Type::Vec(_, a) => type_param_in(a),
        Type::Adt(_, args) => args.iter().find_map(type_param_in),
        _ => None,
    }
}

// Whether the type metavariable k appears in t: solving k to t would make an infinite type.
fn mentions_tmeta(k: usize, t: &Type) -> bool {
    match t {
        Type::Meta(j) => *j == k,
        Type::Fun(a, b) | Type::Pair(a, b) => mentions_tmeta(k, a) || mentions_tmeta(k, b),
        Type::Vec(_, a) => mentions_tmeta(k, a),
        Type::Adt(_, args) => args.iter().any(|a| mentions_tmeta(k, a)),
        _ => false,
    }
}

// One step of the definition of vectors: `(Vec 1 A)` is A, and a vector whose length is known to be
// at least 2 is `(Pair A (Vec k-1 A))`. Taking 1 from the length needs a constant to take it
// from: `(Vec (+ n m) A)` has at least 2 values, but n + m - 1 is not a length we can write.
// Callers resolve t first, so that solved metavariables count.
fn unfold(t: &Type) -> Option<Type> {
    match t {
        Type::Vec(n, a) if n.as_lit() == Some(1) => Some((**a).clone()),
        Type::Vec(n, a) if n.constant >= 1 && n.least() >= 2 => {
            let rest = Index::new(n.constant - 1, n.terms.clone());
            Some(Type::Pair(a.clone(), Box::new(Type::Vec(rest, a.clone()))))
        }
        _ => None,
    }
}

// The two lengths with what they share taken away: the smaller constant, and the terms in both.
fn cancel(m: &Index, n: &Index) -> (Index, Index) {
    let shared = m.constant.min(n.constant);
    let (mut m_terms, mut n_terms) = (Vec::new(), n.terms.clone());
    for t in &m.terms {
        match n_terms.iter().position(|u| u == t) {
            Some(i) => {
                n_terms.remove(i);
            }
            None => m_terms.push(t.clone()),
        }
    }
    (Index::new(m.constant - shared, m_terms), Index::new(n.constant - shared, n_terms))
}

// How many Nats t holds, when t is a vector of Nats: Nat, a Nat paired with one, or `(Vec n Nat)`.
// The length can be a sum, such as n + 1. Callers resolve t first.
fn nats(t: &Type) -> Option<Index> {
    match unfold(t).as_ref().unwrap_or(t) {
        Type::Nat => Some(Index::lit(1)),
        Type::Pair(a, rest) if nats(a) == Some(Index::lit(1)) => Some(nats(rest)?.plus(&Index::lit(1))),
        Type::Vec(n, a) if **a == Type::Nat => Some(n.clone()),
        _ => None,
    }
}

// Whether the term, an implicit parameter or a metavariable, is in the length of a vector in t.
fn mentions(t: &Type, term: &Term) -> bool {
    match t {
        Type::Vec(n, a) => n.terms.contains(term) || mentions(a, term),
        Type::Fun(a, b) | Type::Pair(a, b) => mentions(a, term) || mentions(b, term),
        _ => false,
    }
}

struct Checker<'a> {
    src: &'a str,
    // The syntax `src` is written in, for messages (`lang::Syntax`).
    syntax: Syntax,
    module: &'a Module,
    globals: HashMap<&'a str, Scheme<'a>>,
    // The variables in scope, innermost last. A name can appear more than once: the last one
    // shadows the others, so lookups search from the end.
    // The third field says whether the variable holds a function pointer: a function-typed binder
    // marked ω, which only ever receives one (`Source`).
    locals: Vec<(&'a str, Type, bool)>,
    // The lengths in scope in the definition being checked: its implicit parameters, and the m of
    // each length match whose last arm is being checked.
    rigid: Vec<String>,
    // What some of those lengths are in the arm being checked, innermost last: n is 1, or n is m + 1.
    values: Vec<(String, Index)>,
    metas: Vec<Meta<'a>>, // the metavariables made in the definition being checked, by number
    // The type metavariables made in the definition being checked, by number, with their solutions.
    tmetas: Vec<Option<Type>>,
    // Each use of a definition with implicit parameters: the expression's position, and its
    // metavariables, numbered from the first, which are solved by the end of the definition.
    calls: Vec<(usize, usize, usize)>,
    // Each `(sort v)`: the expression's position, and the length, which may still hold metavariables.
    sorts: Vec<(usize, Index)>,
    // Each `(top k v)`: position and the vector's length (k is already a literal on the node).
    tops: Vec<(usize, Index)>,
    // Active `(mark M e)` wrappers, outermost first. Type errors mention them so the message
    // names the main-language form (`proposals/done/sugar-layer.md` Phase 5).
    marks: Vec<&'a Sexp>,
    current: &'a str,       // the definition being checked
    // The definition `app` is about to infer as the head of a call, and how many arguments the call
    // gives it, so that a definition sharing a function parameter is only used with that argument.
    calling: Option<(usize, usize)>,
    bound: Vec<Bound<'a>>, // every binder checked so far, for the census
}

impl<'a> Checker<'a> {
    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        let msg = if self.marks.is_empty() {
            msg.to_string()
        } else {
            let path = self
                .marks
                .iter()
                .map(|m| m.to_string())
                .collect::<Vec<_>>()
                .join(" → ");
            format!("in expansion of {path}: {msg}")
        };
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    // A type as the program writes it.
    fn show<'t>(&self, t: &'t Type) -> lang::syntax::Shown<'t> {
        t.show(self.syntax)
    }

    // What the program calls a λ: `fn` in the core, a closure on the surface.
    fn closure(&self) -> &'static str {
        match self.syntax {
            Syntax::Core => "fn",
            Syntax::Surface => "closure",
        }
    }

    // Code to suggest, as the program would write it.
    fn code<'s>(&self, core: &'s str, surface: &'s str) -> &'s str {
        match self.syntax {
            Syntax::Core => core,
            Syntax::Surface => surface,
        }
    }

    fn with_mark<T>(&mut self, marker: &'a Sexp, f: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        self.marks.push(marker);
        let result = f(self);
        self.marks.pop();
        result
    }

    fn expect_lines(&mut self, e: &'a Expr) -> Result<(), Error> {
        self.check(e, &Type::Lines)
    }

    // Fails unless e's type, found, can be made the type expected, solving metavariables to do so.
    fn expect(&mut self, e: &Expr, found: &Type, expected: &Type) -> Result<(), Error> {
        if self.unify(found, expected) {
            return Ok(());
        }
        let (expected, found) = (self.resolve(expected), self.resolve(found));
        self.error(e.pos, format!("expected {}, found {}", self.show(&expected), self.show(&found)))
    }

    // Makes a and b equal by solving metavariables, or says they can't be. A failed attempt undoes
    // the solutions it made, by restoring a copy of `metas`.
    fn unify(&mut self, a: &Type, b: &Type) -> bool {
        lang::deep(|| self.unify_node(a, b))
    }

    fn unify_node(&mut self, a: &Type, b: &Type) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        // An unknown type is solved to the other side, unless that holds it (an infinite type).
        match (&a, &b) {
            (Type::Meta(i), Type::Meta(j)) if i == j => return true,
            (Type::Meta(k), t) | (t, Type::Meta(k)) => {
                if mentions_tmeta(*k, t) {
                    return false;
                }
                self.tmetas[*k] = Some(t.clone());
                return true;
            }
            _ => {}
        }
        // Two vectors: try their lengths and elements first, before unfolding either.
        if let (Type::Vec(m, x), Type::Vec(n, y)) = (&a, &b) {
            let saved = self.snapshot();
            if self.unify_index(m, n) && self.unify(x, y) {
                return true;
            }
            self.restore(saved);
        }
        if let Some(a) = unfold(&a) {
            return self.unify(&a, &b);
        }
        if let Some(b) = unfold(&b) {
            return self.unify(&a, &b);
        }
        match (&a, &b) {
            // A vector whose length has an unknown in it, against a type that is not a vector:
            // count how many values u holds. If u has one of those unknowns in it, there is no
            // finite answer, as in ?0 = ?0 + 1.
            (Type::Vec(n, t), u) | (u, Type::Vec(n, t)) if n.has_meta() => {
                if n.terms.iter().any(|term| matches!(term, Term::Meta(_)) && mentions(u, term)) {
                    return false;
                }
                match self.count(t, u) {
                    Some(length) => self.unify_index(n, &length),
                    None => false,
                }
            }
            (Type::Fun(a1, b1), Type::Fun(a2, b2)) | (Type::Pair(a1, b1), Type::Pair(a2, b2)) => {
                self.unify(a1, a2) && self.unify(b1, b2)
            }
            (Type::Adt(n1, xs), Type::Adt(n2, ys)) if n1 == n2 && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    if !self.unify(x, y) {
                        return false;
                    }
                }
                true
            }
            _ => a == b,
        }
    }

    // The length k for which `(Vec k t)` is u: 1 if u is t, one more than the rest's length if u
    // is a pair of t and the rest, and n if u is `(Vec n t)`. The shortest length wins.
    fn count(&mut self, t: &Type, u: &Type) -> Option<Index> {
        let saved = self.snapshot();
        if self.unify(t, u) {
            return Some(Index::lit(1));
        }
        self.restore(saved.clone());
        let u = self.resolve(u);
        match unfold(&u).unwrap_or(u) {
            Type::Pair(first, rest) => {
                if self.unify(t, &first)
                    && let Some(k) = self.count(t, &rest)
                {
                    return Some(k.plus(&Index::lit(1)));
                }
            }
            Type::Vec(n, a) if self.unify(t, &a) => return Some(n),
            _ => {}
        }
        self.restore(saved);
        None
    }

    // Makes two lengths equal: cancels what they share, then solves a metavariable that is left
    // alone on one side, as long as the other side is a length, at least 1, without it.
    fn unify_index(&mut self, m: &Index, n: &Index) -> bool {
        let (m, n) = cancel(&self.resolve_index(m), &self.resolve_index(n));
        if m == n {
            return true;
        }
        for (lone, other) in [(&m, &n), (&n, &m)] {
            if let (0, [term @ Term::Meta(k)]) = (lone.constant, lone.terms.as_slice())
                && !other.terms.contains(term)
                && other.least() >= 1
            {
                self.metas[*k].solution = Some(other.clone());
                return true;
            }
        }
        false
    }

    // A length with every solved metavariable replaced by its solution, and every length the
    // current arm of a length match knows replaced by what it is.
    fn resolve_index(&self, n: &Index) -> Index {
        n.terms.iter().fold(Index::lit(n.constant), |sum, term| {
            let solution = match term {
                Term::Meta(k) => self.metas[*k].solution.as_ref(),
                Term::Var(x) => self.values.iter().rev().find(|(y, _)| y == x).map(|(_, n)| n),
            };
            match solution {
                Some(solution) => sum.plus(&self.resolve_index(solution)),
                None => sum.plus(&Index::term(term.clone())),
            }
        })
    }

    // t with every solved metavariable, of a length or of a type, replaced by its solution.
    fn resolve(&self, t: &Type) -> Type {
        lang::deep(|| match t {
            Type::Meta(k) => match &self.tmetas[*k] {
                Some(solution) => self.resolve(solution),
                None => t.clone(),
            },
            Type::Vec(n, a) => Type::Vec(self.resolve_index(n), Box::new(self.resolve(a))),
            Type::Fun(a, b) => Type::Fun(Box::new(self.resolve(a)), Box::new(self.resolve(b))),
            Type::Pair(a, b) => Type::Pair(Box::new(self.resolve(a)), Box::new(self.resolve(b))),
            Type::Adt(name, args) => Type::Adt(name.clone(), args.iter().map(|a| self.resolve(a)).collect()),
            _ => t.clone(),
        })
    }

    // Both kinds of metavariable, so a failed attempt at unifying can put them back.
    fn snapshot(&self) -> (Vec<Meta<'a>>, Vec<Option<Type>>) {
        (self.metas.clone(), self.tmetas.clone())
    }

    fn restore(&mut self, (metas, tmetas): (Vec<Meta<'a>>, Vec<Option<Type>>)) {
        self.metas = metas;
        self.tmetas = tmetas;
    }

    // A new unknown type.
    fn new_tmeta(&mut self) -> Type {
        self.tmetas.push(None);
        Type::Meta(self.tmetas.len() - 1)
    }

    // The type of a use of the definition `name`: its scheme with a new metavariable for each
    // implicit length and each type parameter.
    fn instantiate(&mut self, name: &'a str, implicits: &'a [String], type_params: &[String], ty: &Type, pos: usize) -> Type {
        let first = self.metas.len();
        self.metas.extend(implicits.iter().map(|n| Meta { solution: None, implicit: n, def: name, pos }));
        let fresh = |term: &Term| match term {
            Term::Var(x) => Term::Meta(first + implicits.iter().position(|y| y == x).expect("the signature was checked")),
            Term::Meta(_) => term.clone(),
        };
        let ty = map_indices(ty, &mut |n| Index::new(n.constant, n.terms.iter().map(fresh).collect()));
        let args: Vec<Type> = type_params.iter().map(|_| self.new_tmeta()).collect();
        ty.subst(type_params, &args)
    }

    // Fails if t has a length that is neither a literal nor an implicit parameter in scope.
    fn well_formed(&self, t: &Type, pos: usize) -> Result<(), Error> {
        let mut unknown = None;
        map_indices(t, &mut |n| {
            for term in &n.terms {
                if let Term::Var(x) = term
                    && !self.rigid.contains(x)
                {
                    unknown = Some(x.clone());
                }
            }
            n.clone()
        });
        match unknown {
            Some(x) => self.error(pos, format!("`{x}` is not an implicit parameter of this definition")),
            None => Ok(()),
        }
    }

    // Records a binder for the census, with its quantity: the one written, read through the
    // semiring, or its type's default. A written word that names no quantity is an error. `_`
    // binds nothing.
    //
    // A function-typed binder marked ω must only ever hold a function pointer (`Source`), which a
    // `DUP` copies as a `REF` without entering it. Returns whether the binder holds one.
    fn bind(&mut self, name: &'a str, written: Option<&str>, ty: &Type, scope: &'a Expr, source: Source<'a>) -> Result<bool, Error> {
        let declared = match written {
            Some(q) => match Affine::parse(q) {
                Some(q) => Some(q),
                None => return self.error(scope.pos, format!("`{q}` on `{name}` is not a quantity: write {}", Affine::SPELLINGS)),
            },
            None => None,
        };
        if name == "_" {
            return Ok(false);
        }
        {
            let ty = self.resolve(ty);
            let (declared, written) = match declared {
                Some(q) => (q, true),
                None => (default_quantity(&ty), false),
            };
            if declared.allows_copy() && matches!(ty, Type::Fun(..)) {
                match source {
                    // Every call site is checked instead (`app`).
                    Source::Param => {}
                    Source::Let(value) if self.is_pointer(value) => {}
                    Source::Let(_) => {
                        return self.error(scope.pos, format!(
                            "`{name}` is marked {}, but its value may be a closure, and a closure can't be shared: \
                             bind a definition, a constructor, or a {} that uses no local variable",
                            self.syntax.quantity(declared), self.closure()
                        ));
                    }
                    Source::Lambda => {
                        return self.error(scope.pos, format!(
                            "`{name}` is marked {}, but a {}'s parameter can't share a function, because its callers \
                             aren't known: make it a parameter of a definition instead",
                            self.syntax.quantity(declared), self.closure()
                        ));
                    }
                    Source::Other => {
                        return self.error(scope.pos, format!(
                            "`{name}` is marked {}, but a function can be shared only as a definition's parameter \
                             or a `let`, where the checker sees the value it gets",
                            self.syntax.quantity(declared)
                        ));
                    }
                }
                self.bound.push(Bound { def: self.current, name, ty, scope, declared, written });
                return Ok(true);
            }
            // A quantity that allows copying needs a type a `DUP` may copy (§3). Defaults never
            // allow copying a type that isn't copyable, so only a written quantity can fail here.
            if declared.allows_copy() && !copyable(&ty, self.module) {
                let param_why;
                let why = match (&ty, type_param_in(&ty)) {
                    (Type::Stream | Type::Lines, _) => "console input and output must not be duplicated",
                    (_, Some(a)) => {
                        param_why = format!("`{a}` could be any type, including one that can't be shared");
                        param_why.as_str()
                    }
                    _ => "its values can hold a closure or a console stream",
                };
                return self.error(scope.pos, format!(
                    "`{name}` is marked {}, but a {} can't be shared: {why}",
                    self.syntax.quantity(declared),
                    self.show(&ty)
                ));
            }
            self.bound.push(Bound { def: self.current, name, ty, scope, declared, written });
        }
        Ok(false)
    }

    // Whether the global x, used at pos, is a definition with a shared function parameter that this
    // use doesn't supply, so that nothing could check the function passed there.
    fn misses_shared_fn(&self, x: &str, pos: usize) -> bool {
        let given = match self.calling {
            Some((p, n)) if p == pos => n,
            _ => 0,
        };
        self.module.defs.iter().find(|d| d.name == x).is_some_and(|def| shared_fn_params(def).last().is_some_and(|&(i, _)| given <= i))
    }

    // Whether e is a function pointer: a definition with parameters or a constructor named as a
    // value, a local that holds a pointer, or a λ that captures no local variable, which lowering
    // lifts into a definition (`compiler/src/lower.rs`, `lift_closed_lambdas`). A partial
    // application is not one: it holds the arguments it has already been given.
    fn is_pointer(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Mark(_, inner) => self.is_pointer(inner),
            ExprKind::Var(x, _) => match self.locals.iter().rev().find(|(y, _, _)| y == x) {
                Some((_, _, pointer)) => *pointer,
                // A definition with parameters is a `REF`. One without is evaluated where it is
                // used, and its value may be a closure, so it is not a pointer.
                None => match self.module.defs.iter().find(|d| &d.name == x) {
                    Some(def) => !def.params.is_empty(),
                    None => self.module.ctor(x).is_some(),
                },
            },
            ExprKind::Fn(..) => self.locals.iter().all(|(x, _, _)| uses::<Affine>(x, e) == Affine::Zero),
            _ => false,
        }
    }

    fn def(&mut self, def: &'a Def) -> Result<DefFreeze, Error> {
        self.current = &def.name;
        for (x, t) in &def.params {
            let written = def.param_quantities.iter().find(|(y, _)| y == x).map(|(_, q)| q.as_str());
            self.bind(x, written, t, &def.body, Source::Param)?;
        }
        for (i, (x, _)) in def.params.iter().enumerate() {
            if x != "_" && def.params[..i].iter().any(|(y, _)| y == x) {
                return self.error(def.pos, format!("parameter `{x}` of `{}` appears twice", def.name));
            }
        }
        // Every length in the signature must be an implicit parameter, and every implicit parameter
        // must be the length of a parameter's type, so that a call's arguments determine it.
        self.rigid = def.implicits.clone();
        self.values.clear();
        self.calls.clear();
        self.sorts.clear();
        self.tops.clear();
        for (i, n) in def.implicits.iter().enumerate() {
            if def.implicits[..i].contains(n) {
                return self.error(def.pos, format!("implicit parameter `{n}` of `{}` appears twice", def.name));
            }
            if !def.params.iter().any(|(_, t)| mentions(t, &Term::Var(n.clone()))) {
                let msg = format!("implicit parameter `{n}` of `{}` must be a length in a parameter's type, so calls can infer it", def.name);
                return self.error(def.pos, msg);
            }
        }
        for t in def.params.iter().map(|(_, t)| t).chain([&def.result]) {
            self.well_formed(t, def.pos)?;
        }
        self.metas.clear();
        self.tmetas.clear();
        self.locals.clear();
        let pointers: Vec<bool> = def.params.iter().map(|(x, t)| shares_fn(written_quantity(def, x), t)).collect();
        self.locals.extend(def.params.iter().zip(pointers).map(|((x, t), p)| (x.as_str(), t.clone(), p)));
        self.check(&def.body, &def.result)?;
        // Every use of a definition with implicit parameters must have determined them.
        if let Some(m) = self.metas.iter().find(|m| m.solution.is_none()) {
            return self.error(m.pos, format!("can't infer the implicit parameter `{}` of `{}` here", m.implicit, m.def));
        }
        // Resolve lengths for specialization and deferred `sort`; `check` freezes them into fields.
        let calls = std::mem::take(&mut self.calls)
            .into_iter()
            .map(|(pos, first, count)| {
                let ks = (first..first + count).map(|k| self.resolve_index(&Index::term(Term::Meta(k)))).collect();
                (pos, ks)
            })
            .collect();
        let sorts = std::mem::take(&mut self.sorts)
            .into_iter()
            .map(|(pos, n)| (pos, self.resolve_index(&n)))
            .collect();
        let tops = std::mem::take(&mut self.tops)
            .into_iter()
            .map(|(pos, n)| (pos, self.resolve_index(&n)))
            .collect();
        Ok(DefFreeze { calls, sorts, tops })
    }

    // Checks e against the type expected, pushing that type into e's parts where they can use it.
    fn check(&mut self, e: &'a Expr, expected: &Type) -> Result<(), Error> {
        lang::deep(|| self.check_node(e, expected))
    }

    fn check_node(&mut self, e: &'a Expr, expected: &Type) -> Result<(), Error> {
        let mut expected = self.resolve(expected);
        // A vector of 1 is its value, so an expected (Vec 1 A) expects an A.
        while let Type::Vec(n, a) = &expected
            && n.as_lit() == Some(1)
        {
            expected = (**a).clone();
        }
        match &e.kind {
            // A λ checked against a function type takes its parameter's type from it, so it needs
            // no annotation. An annotation it has must agree.
            ExprKind::Fn(q, x, annotation, body) => {
                let Type::Fun(param, result) = &expected else { return self.infer_then_expect(e, &expected) };
                if let Some(t) = annotation {
                    self.well_formed(t, e.pos)?;
                    if !self.unify(t, param) {
                        let param = self.resolve(param);
                        let lambda = self.code("λ", "closure");
                        return self.error(e.pos, format!("this {lambda}'s parameter is a {}, but a {} is expected", self.show(t), self.show(&param)));
                    }
                }
                self.check_with(x, q.as_deref(), (**param).clone(), body, result, Source::Lambda)
            }
            ExprKind::App(..) => {
                let found = self.app(e, Some(&expected))?;
                self.expect(e, &found, &expected)
            }
            ExprKind::Let(q, Pattern::Name(x), value, body) => {
                let t = self.infer(value)?;
                self.check_with(x, q.as_deref(), t, body, &expected, Source::Let(value))
            }
            ExprKind::Let(q, Pattern::Pair(x, y), value, body) => {
                let (a, b) = self.split(e, x, y, value)?;
                let p = self.bind(x, q.as_deref(), &a, body, Source::Other)?;
                self.locals.push((x, a, p));
                let result = self.check_with(y, q.as_deref(), b, body, &expected, Source::Other);
                self.locals.pop();
                result
            }
            ExprKind::If(c, then, otherwise) => {
                self.check(c, &Type::Bool)?;
                self.check(then, &expected)?;
                self.check(otherwise, &expected)
            }
            ExprKind::Match(scrutinee, arms, n, default) => {
                self.check(scrutinee, &Type::Nat)?;
                self.check_with(n, None, Type::Nat, default, &expected, Source::Other)?;
                arms.iter().try_for_each(|arm| self.check(arm, &expected))
            }
            ExprKind::MatchAdt(scrutinee, arms) => {
                let t = self.infer(scrutinee)?;
                self.check_match_adt(e.pos, &t, arms, Some(&expected))?;
                Ok(())
            }
            ExprKind::Pair(a, b) => match unfold(&expected).unwrap_or_else(|| expected.clone()) {
                Type::Pair(ta, tb) => {
                    self.check(a, &ta)?;
                    self.check(b, &tb)
                }
                _ => self.infer_then_expect(e, &expected),
            },
            ExprKind::Vec(items) => self.check_items(e, items, &expected),
            ExprKind::Mark(marker, inner) => self.with_mark(marker, |c| c.check(inner, &expected)),
            // `sort` keeps the type of the vector it sorts, so v is checked against the same type.
            ExprKind::SortVec(v, _, _) => {
                self.check(v, &expected)?;
                let t = self.resolve(&expected);
                self.sort_length(v, e.pos, t).map(|_| ())
            }
            ExprKind::TopVec(k, v, _, _) => {
                let result = self.top_result_type(*k, v, e.pos)?;
                self.expect(e, &result, &expected)
            }
            // Each arm is checked knowing what n is there. The last arm brings in a new length, m.
            ExprKind::MatchLength(n, arms, m, default) => {
                if !self.rigid.contains(n) {
                    return self.error(e.pos, format!("`{n}` is not a length here: a match whose arms start at 1 is on an implicit parameter"));
                }
                if self.rigid.contains(m) {
                    return self.error(default.pos, format!("`{m}` already names a length; the last arm needs a new name"));
                }
                for (i, arm) in arms.iter().enumerate() {
                    self.values.push((n.clone(), Index::lit(i as u32 + 1)));
                    let result = self.check(arm, &expected);
                    self.values.pop();
                    result?;
                }
                self.rigid.push(m.clone());
                self.values.push((n.clone(), Index::new(arms.len() as u32, vec![Term::Var(m.clone())])));
                let result = self.check(default, &expected);
                self.values.pop();
                self.rigid.pop();
                result
            }
            // `(end)` is `*` for both a Nat stream and a line stream.
            ExprKind::End if matches!(expected, Type::Stream | Type::Lines) => Ok(()),
            _ => self.infer_then_expect(e, &expected),
        }
    }

    fn infer_then_expect(&mut self, e: &'a Expr, expected: &Type) -> Result<(), Error> {
        let found = self.infer(e)?;
        self.expect(e, &found, expected)
    }

    // Checks e against expected, with the binder x of type t in scope.
    fn check_with(&mut self, x: &'a str, q: Option<&str>, t: Type, e: &'a Expr, expected: &Type, source: Source<'a>) -> Result<(), Error> {
        let p = self.bind(x, q, &t, e, source)?;
        self.locals.push((x, t, p));
        let result = self.check(e, expected);
        self.locals.pop();
        result
    }

    // `(vec e …)` against an expected type. A length still unknown is first set to the number of
    // values. Then the type unfolds to pairs, and each value is checked against its side, so the
    // values can use the element type: `(vec (fn x x) (fn x (+ x 1)))` against
    // `(Vec 2 (-> Nat Nat))` needs no annotations.
    fn check_items(&mut self, e: &'a Expr, items: &'a [Expr], expected: &Type) -> Result<(), Error> {
        if let Type::Vec(n, _) = expected
            && n.has_meta()
        {
            self.unify_index(n, &Index::lit(items.len() as u32));
        }
        let mut expected = self.resolve(expected);
        // Too few values for a length with names in it, such as two for `n + 2`: every length is
        // at least 1, so no `n` fits. Said here, since the type the last value would be checked
        // against, `(Vec (+ ?0 1) Nat)`, names neither the length nor the reason.
        if let Type::Vec(n, _) = &expected
            && n.as_lit().is_none()
            && (n.least() as usize) > items.len()
        {
            let s = if items.len() == 1 { "" } else { "s" };
            return self.error(
                e.pos,
                format!(
                    "this vector has {} value{s}, but at least {} are needed here, since every length is at least 1",
                    items.len(),
                    n.least()
                ),
            );
        }
        // A known length that is wrong is reported for the whole vector, not for one of its values.
        if let Type::Vec(n, _) = &expected
            && let Some(k) = n.as_lit()
            && k as usize != items.len()
        {
            return self.infer_then_expect(e, &expected);
        }
        for (i, item) in items.iter().enumerate() {
            if i == items.len() - 1 {
                return self.check(item, &expected);
            }
            match unfold(&expected).unwrap_or_else(|| expected.clone()) {
                Type::Pair(first, rest) => {
                    self.check(item, &first)?;
                    expected = self.resolve(&rest);
                }
                _ => {
                    let found = self.infer_items(&items[i..])?;
                    return self.expect(e, &found, &expected);
                }
            }
        }
        unreachable!("a vector has at least one value")
    }

    // `(vec e …)` with no expected type: every value has the first one's type.
    fn infer_items(&mut self, items: &'a [Expr]) -> Result<Type, Error> {
        let t = self.infer(&items[0])?;
        for item in &items[1..] {
            self.check(item, &t)?;
        }
        Ok(Type::Vec(Index::lit(items.len() as u32), Box::new(t)))
    }

    // A call, `(f a b …)`. f's type gives the parameter types and the result. An expected type is
    // unified with the result first, so it can solve f's implicit parameters, and the arguments
    // are then checked against parameter types that already know their lengths.
    fn app(&mut self, e: &'a Expr, expected: Option<&Type>) -> Result<Type, Error> {
        // The applications from the innermost, `(f a)`, outwards: each one's function and argument.
        let mut apps = Vec::new();
        let mut head = e;
        while let ExprKind::App(f, a) = &head.kind {
            apps.push((f.as_ref(), a.as_ref()));
            head = f;
        }
        apps.reverse();
        let core = strip_marks(head);
        self.calling = Some((core.pos, apps.len()));
        let inferred = self.infer(head);
        self.calling = None;
        let mut t = inferred?;
        let mut params = Vec::new();
        for (f, _) in &apps {
            match self.resolve(&t) {
                Type::Fun(param, result) => {
                    params.push(*param);
                    t = *result;
                }
                other => return self.error(f.pos, format!("this is applied to an argument, but its type is {}", self.show(&other))),
            }
        }
        if let Some(expected) = expected {
            // If the result can't be the expected type, the caller reports it; undo any solutions.
            let saved = self.snapshot();
            if !self.unify(&t, expected) {
                self.restore(saved);
            }
        }
        for ((_, a), param) in apps.iter().zip(&params) {
            self.check(a, param)?;
        }
        // A definition that shares a function parameter must be given a function pointer there.
        if let ExprKind::Var(g, _) = &core.kind
            && !self.locals.iter().any(|(y, _, _)| y == g)
            && let Some(def) = self.module.defs.iter().find(|d| &d.name == g)
        {
            for (i, x) in shared_fn_params(def) {
                if let Some((_, a)) = apps.get(i)
                    && !self.is_pointer(a)
                {
                    return self.error(a.pos, format!(
                        "`{g}` shares its parameter `{x}`, so it needs a function pointer here, not a closure: \
                         pass a definition, a constructor, or a {} that uses no local variable",
                        self.closure()
                    ));
                }
            }
        }
        Ok(t)
    }

    // The types of the two parts that `(let ((x y) value) …)` binds. A vector of known length 2
    // or more unfolds to a pair: its first value and the rest.
    fn split(&mut self, e: &'a Expr, x: &str, y: &str, value: &'a Expr) -> Result<(Type, Type), Error> {
        let t = self.infer(value)?;
        let t = self.resolve(&t);
        let parts = match unfold(&t).unwrap_or(t) {
            Type::Pair(a, b) => (*a, *b),
            Type::Vec(n, _) => {
                let msg = format!("only a vector known to have 2 or more values can be taken apart; this one has length {n}");
                return self.error(value.pos, msg);
            }
            // One cell of a stream: the head and the tail. `*` has no cell.
            Type::Stream => (Type::Nat, Type::Stream),
            Type::Lines => (Type::String, Type::Lines),
            _ => {
                let form = self.code("`(let ((x y) e) e)`", "`let (x, y) = e;`");
                return self.error(value.pos, format!("only a pair, a stream, or lines can be taken apart with {form}"));
            }
        };
        if x == y && x != "_" {
            return self.error(e.pos, format!("`{x}` is bound twice"));
        }
        Ok(parts)
    }

    // Records the length of the vector `(sort v)` sorts, whose type is t, for lowering to build
    // the network for. t must be a vector of Nats. A length such as n is fine: specialization
    // gives it a value in each copy of the definition. `pos` is the `(sort v)` expression's
    // position, so the freeze pass can write into that node.
    fn sort_length(&mut self, v: &Expr, pos: usize, t: Type) -> Result<Type, Error> {
        match nats(&t) {
            Some(n) => {
                self.sorts.push((pos, n));
                Ok(t)
            }
            None => {
                let (form, vec) = (self.code("`(sort v)`", "`sort(v)`"), self.code("(Vec n Nat)", "`Vec<Nat, n>`"));
                self.error(v.pos, format!("{form} sorts a vector of Nats, {vec}, not {}", self.show(&t)))
            }
        }
    }

    /// Infer `(top k v)`: `v` is `(Vec n Nat)`, result is `Nat` when k = 1 else `(Vec k Nat)`.
    fn top_result_type(&mut self, k: u32, v: &'a Expr, pos: usize) -> Result<Type, Error> {
        let t = self.infer(v)?;
        let t = self.resolve(&t);
        let Some(n) = nats(&t) else {
            let (form, vec) = (self.code("`(top k v)`", "`top(k, v)`"), self.code("(Vec n Nat)", "`Vec<Nat, n>`"));
            return self.error(v.pos, format!("{form} needs a vector of Nats, {vec}, not {}", self.show(&t)));
        };
        if let Some(n_lit) = n.as_lit()
            && k > n_lit
        {
            let form = match self.syntax {
                Syntax::Core => format!("`(top {k} v)`"),
                Syntax::Surface => format!("`top({k}, v)`"),
            };
            return self.error(pos, format!("{form} needs at least {k} elements, and v has length {n_lit}"));
        }
        self.tops.push((pos, n));
        if k == 1 {
            Ok(Type::Nat)
        } else {
            Ok(Type::Vec(Index::lit(k), Box::new(Type::Nat)))
        }
    }

    // The type of e, with the binder x of type t in scope.
    fn infer_with(&mut self, x: &'a str, q: Option<&str>, t: Type, e: &'a Expr, source: Source<'a>) -> Result<Type, Error> {
        let p = self.bind(x, q, &t, e, source)?;
        self.locals.push((x, t, p));
        let result = self.infer(e);
        self.locals.pop();
        result
    }

    fn infer(&mut self, e: &'a Expr) -> Result<Type, Error> {
        lang::deep(|| self.infer_node(e))
    }

    fn infer_node(&mut self, e: &'a Expr) -> Result<Type, Error> {
        match &e.kind {
            ExprKind::Var(x, _) => {
                if let Some((_, t, _)) = self.locals.iter().rev().find(|(y, _, _)| y == x) {
                    return Ok(t.clone());
                }
                match self.globals.get(x.as_str()) {
                    Some(_) if self.misses_shared_fn(x, e.pos) => {
                        let def = self.module.defs.iter().find(|d| &d.name == x).unwrap();
                        let (i, p) = *shared_fn_params(def).last().unwrap();
                        self.error(e.pos, format!(
                            "`{x}` shares its parameter `{p}`, so it must be called with that argument given: \
                             apply it to at least {} here",
                            if i == 0 { "1 argument".to_string() } else { format!("{} arguments", i + 1) }
                        ))
                    }
                    Some(scheme) => {
                        let (implicits, type_params, ty) = (scheme.implicits, scheme.type_params, scheme.ty.clone());
                        if !implicits.is_empty() {
                            self.calls.push((e.pos, self.metas.len(), implicits.len()));
                        }
                        Ok(self.instantiate(x, implicits, type_params, &ty, e.pos))
                    }
                    None => {
                        let module = self.module;
                        if let Some((data, tag)) = module.ctor(x) {
                            // Each use of a constructor of a generic data type gets new unknowns for
                            // its type arguments: `Nil` is a `(List _)` until something says which.
                            let args: Vec<Type> = data.params.iter().map(|_| self.new_tmeta()).collect();
                            let ctor = &data.ctors[tag];
                            let ty = ctor.fields.iter().rev().fold(Type::Adt(data.name.clone(), args.clone()), |r, t| {
                                Type::Fun(Box::new(t.subst(&data.params, &args)), Box::new(r))
                            });
                            return Ok(ty);
                        }
                        self.error(e.pos, format!("`{x}` is not defined"))
                    }
                }
            }
            ExprKind::Nat(_) => Ok(Type::Nat),
            ExprKind::W32(_) => Ok(Type::W32),
            ExprKind::Bool(_) => Ok(Type::Bool),
            ExprKind::Str(_) => Ok(Type::String),
            ExprKind::Cat(a, b) => {
                let ta = self.infer(a)?;
                let tb = self.infer(b)?;
                self.expect(a, &ta, &Type::String)?;
                self.expect(b, &tb, &Type::String)?;
                Ok(Type::String)
            }
            ExprKind::App(..) => self.app(e, None),
            ExprKind::Fn(q, x, Some(t), body) => {
                self.well_formed(t, e.pos)?;
                let result = self.infer_with(x, q.as_deref(), t.clone(), body, Source::Lambda)?;
                Ok(Type::Fun(Box::new(t.clone()), Box::new(result)))
            }
            ExprKind::MatchLength(n, ..) => {
                self.error(e.pos, format!("a match on the length `{n}` needs its type from around it, such as a definition's result type"))
            }
            ExprKind::Fn(_, x, None, _) => {
                let form = match self.syntax {
                    Syntax::Core => format!("`(fn ({x} T) e)`"),
                    Syntax::Surface => format!("`|{x}: T| e`"),
                };
                self.error(e.pos, format!("the type of `{x}` is not known here: write {form}"))
            }
            ExprKind::Let(q, Pattern::Name(x), value, body) => {
                let t = self.infer(value)?;
                self.infer_with(x, q.as_deref(), t, body, Source::Let(value))
            }
            ExprKind::Let(q, Pattern::Pair(x, y), value, body) => {
                let (a, b) = self.split(e, x, y, value)?;
                let p = self.bind(x, q.as_deref(), &a, body, Source::Other)?;
                self.locals.push((x, a, p));
                let result = self.infer_with(y, q.as_deref(), b, body, Source::Other);
                self.locals.pop();
                result
            }
            ExprKind::Pair(a, b) => Ok(Type::Pair(Box::new(self.infer(a)?), Box::new(self.infer(b)?))),
            // A marker is admissible: the marked expression has the type it would have without it.
            ExprKind::Mark(marker, inner) => self.with_mark(marker, |c| c.infer(inner)),
            ExprKind::Vec(items) => self.infer_items(items),
            ExprKind::SortVec(v, _, _) => {
                let t = self.infer(v)?;
                let t = self.resolve(&t);
                self.sort_length(v, e.pos, t)
            }
            ExprKind::TopVec(k, v, _, _) => self.top_result_type(*k, v, e.pos),
            ExprKind::Op(op, a, b) => {
                let (ta, tb) = (self.infer(a)?, self.infer(b)?);
                Ok(match op {
                    // On Nats only. On W32s the result depends on how the bits are read, so the
                    // spelling must say: `+u`, `+s`, or `+%` to wrap.
                    Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod | Op::Lt | Op::Min | Op::Max | Op::Shr => {
                        if ta == Type::W32 {
                            let sym = op.symbol();
                            let wrap = if matches!(op, Op::Add | Op::Sub | Op::Mul) { format!(", or `{sym}%` to wrap") } else { String::new() };
                            return self.error(e.pos, format!("`{sym}` is for Nats: on W32s write `{sym}u` or `{sym}s`{wrap}"));
                        }
                        self.expect(a, &ta, &Type::Nat)?;
                        self.expect(b, &tb, &Type::Nat)?;
                        if *op == Op::Lt { Type::Bool } else { Type::Nat }
                    }
                    // The same bits whichever way they are read: two Nats or two W32s.
                    Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shl => {
                        let t = if ta == Type::W32 { Type::W32 } else { Type::Nat };
                        self.expect(a, &ta, &t)?;
                        self.expect(b, &tb, &t)?;
                        t
                    }
                    Op::And | Op::Or => {
                        self.expect(a, &ta, &Type::Bool)?;
                        self.expect(b, &tb, &Type::Bool)?;
                        Type::Bool
                    }
                    // `==` compares two values of the same kind. Nat / Bool / W32 are bit equality;
                    // String compares UTF-8 contents (gap-closing C2).
                    Op::Eq => {
                        if !matches!(ta, Type::Nat | Type::Bool | Type::W32 | Type::String) {
                            return self.error(
                                a.pos,
                                format!("`==` compares a Nat, a W32, a Bool or a String, not {}", self.show(&ta)),
                            );
                        }
                        self.expect(b, &tb, &ta)?;
                        Type::Bool
                    }
                    // The second operand is the target-type literal the syntax stage put there.
                    Op::ToW32 => {
                        self.expect(a, &ta, &Type::Nat)?;
                        Type::W32
                    }
                    Op::NatU => {
                        self.expect(a, &ta, &Type::W32)?;
                        Type::Nat
                    }
                    Op::Word(w, _) => {
                        self.expect(a, &ta, &Type::W32)?;
                        self.expect(b, &tb, &Type::W32)?;
                        if *w == WordOp::Lt { Type::Bool } else { Type::W32 }
                    }
                })
            }
            ExprKind::Array(form, args) => {
                let types: Vec<Type> = args.iter().map(|a| self.infer(a)).collect::<Result<_, _>>()?;
                let nat = |this: &mut Self, e: &Expr, found: &Type| this.expect(e, found, &Type::Nat);
                // `len`, `get`, `set`, `push` and `pop` take an Array or a String. On a String they
                // count and index Unicode scalar values.
                let buf = |this: &Self, e: &Expr, found: &Type| match found {
                    Type::Array | Type::String => Ok(()),
                    _ => this.error(e.pos, format!("expected an Array or a String, found {}", this.show(found))),
                };
                match form {
                    ArrayForm::New => {
                        nat(self, &args[0], &types[0])?;
                        if let Some(fill) = args.get(1) {
                            nat(self, fill, &types[1])?;
                        }
                        Ok(Type::Array)
                    }
                    ArrayForm::Len => {
                        buf(self, &args[0], &types[0])?;
                        Ok(Type::Nat)
                    }
                    ArrayForm::Get => {
                        buf(self, &args[0], &types[0])?;
                        nat(self, &args[1], &types[1])?;
                        Ok(Type::Nat)
                    }
                    ArrayForm::Push => {
                        buf(self, &args[0], &types[0])?;
                        nat(self, &args[1], &types[1])?;
                        Ok(types[0].clone())
                    }
                    ArrayForm::Set => {
                        buf(self, &args[0], &types[0])?;
                        nat(self, &args[1], &types[1])?;
                        nat(self, &args[2], &types[2])?;
                        Ok(types[0].clone())
                    }
                    ArrayForm::Pop => {
                        buf(self, &args[0], &types[0])?;
                        Ok(Type::Pair(Box::new(Type::Nat), Box::new(types[0].clone())))
                    }
                }
            }
            ExprKind::End => Ok(Type::Stream),
            ExprKind::Link(n, s) | ExprKind::Print(n, s) => {
                let tn = self.infer(n)?;
                self.expect(n, &tn, &Type::Nat)?;
                let ts = self.infer(s)?;
                self.expect(s, &ts, &Type::Stream)?;
                Ok(Type::Stream)
            }
            ExprKind::Read(s) => {
                let ts = self.infer(s)?;
                self.expect(s, &ts, &Type::Stream)?;
                Ok(Type::Pair(Box::new(Type::Nat), Box::new(Type::Stream)))
            }
            ExprKind::PrintLn(text, rest) => {
                let tt = self.infer(text)?;
                self.expect(text, &tt, &Type::String)?;
                self.expect_lines(rest)?;
                Ok(Type::Lines)
            }
            ExprKind::ReadLn(s) => {
                self.expect_lines(s)?;
                Ok(Type::Pair(Box::new(Type::String), Box::new(Type::Lines)))
            }
            // The else branch is checked against the then branch's type, so it can use it.
            ExprKind::If(c, then, otherwise) => {
                self.check(c, &Type::Bool)?;
                let t = self.infer(then)?;
                self.check(otherwise, &t)?;
                Ok(t)
            }
            ExprKind::Match(scrutinee, arms, n, default) => {
                self.check(scrutinee, &Type::Nat)?;
                // Every arm must have the default's type. The default comes last in the source, but
                // inferring it first gives one type to check the other arms against.
                let t = self.infer_with(n, None, Type::Nat, default, Source::Other)?;
                for arm in arms {
                    self.check(arm, &t)?;
                }
                Ok(t)
            }
            ExprKind::MatchAdt(scrutinee, arms) => {
                let adt = self.infer(scrutinee)?;
                self.check_match_adt(e.pos, &adt, arms, None)
            }
        }
    }

    // Exhaustive match on an ADT. When `expected` is set, every arm is checked against it; otherwise
    // the first arm's type is inferred and the rest are checked against that.
    fn check_match_adt(
        &mut self,
        pos: usize,
        adt: &Type,
        arms: &'a [AdtArm],
        expected: Option<&Type>,
    ) -> Result<Type, Error> {
        let module = self.module;
        let adt = self.resolve(adt);
        let (data, args) = match &adt {
            Type::Adt(name, args) => (module.data(name).expect("Adt names come from the module"), args.clone()),
            // A value whose type isn't known yet: the arms' constructors say which data type it is.
            Type::Meta(_) if let Some((data, _)) = arms.first().and_then(|a| module.ctor(&a.ctor)) => {
                let args: Vec<Type> = data.params.iter().map(|_| self.new_tmeta()).collect();
                self.unify(&adt, &Type::Adt(data.name.clone(), args.clone()));
                (data, args)
            }
            _ => return self.error(pos, format!("expected a data type to match on, found {}", self.show(&adt))),
        };
        let name = &data.name;
        if arms.len() != data.ctors.len() {
            return self.error(
                pos,
                format!("`{name}` has {} constructors; match needs one arm for each", data.ctors.len()),
            );
        }
        let mut seen = std::collections::HashSet::new();
        let mut result: Option<Type> = expected.cloned();
        for arm in arms {
            let Some(ctor) = data.ctors.iter().find(|c| c.name == arm.ctor) else {
                return self.error(arm.pos, format!("`{}` is not a constructor of `{name}`", arm.ctor));
            };
            if !seen.insert(arm.ctor.as_str()) {
                return self.error(arm.pos, format!("duplicate arm for `{}`", arm.ctor));
            }
            if arm.binders.len() != ctor.fields.len() {
                return self.error(
                    arm.pos,
                    format!(
                        "`{}` takes {} field{}, but this arm binds {}",
                        arm.ctor,
                        ctor.fields.len(),
                        if ctor.fields.len() == 1 { "" } else { "s" },
                        arm.binders.len()
                    ),
                );
            }
            for (i, b) in arm.binders.iter().enumerate() {
                if b != "_" && arm.binders[..i].iter().any(|x| x == b) {
                    return self.error(arm.pos, format!("binder `{b}` appears twice"));
                }
            }
            let depth = self.locals.len();
            for (b, t) in arm.binders.iter().zip(&ctor.fields) {
                let t = t.subst(&data.params, &args);
                let p = self.bind(b, None, &t, &arm.body, Source::Other)?;
                self.locals.push((b.as_str(), t, p));
            }
            match &result {
                Some(t) => {
                    self.check(&arm.body, t)?;
                }
                None => {
                    result = Some(self.infer(&arm.body)?);
                }
            }
            self.locals.truncate(depth);
        }
        Ok(result.expect("a match has at least one arm"))
    }

}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::parse;

    fn ok(src: &str) {
        let mut module = parse(src).unwrap();
        if let Err(e) = check(src, &mut module) {
            panic!("{src:?} should check, but: {e}");
        }
    }

    fn error(src: &str) -> String {
        let mut module = parse(src).unwrap();
        match check(src, &mut module) {
            Err(e) => e.0,
            Ok(()) => panic!("expected a type error for {src:?}"),
        }
    }

    // A definition whose body is e and whose result type is t.
    fn body(t: &str, e: &str) -> String {
        format!("(def (main) {t} {e})")
    }

    // The census of a program: (binder, used, declared, written) for each binder over its quantity.
    fn census_of(src: &str) -> Vec<(String, Affine, Affine, bool)> {
        let module = parse(src).unwrap();
        census(src, &module).unwrap().into_iter().map(|f| (f.binder, f.used, f.declared, f.written)).collect()
    }

    #[test]
    fn census_uses_written_quantities_over_defaults() {
        use Affine::*;
        let twice = |param: &str| format!("(def (f {param}) Nat (+ (len xs) (len xs))) (def (main) Nat 0)");
        // An Array defaults to 1, so two uses are reported; writing ω (or w) allows them.
        assert_eq!(census_of(&twice("(xs Array)")), vec![("xs".into(), Many, One, false)]);
        assert_eq!(census_of(&twice("(ω xs Array)")), vec![]);
        assert_eq!(census_of(&twice("(w xs Array)")), vec![]);
        assert_eq!(census_of(&twice("(1 xs Array)")), vec![("xs".into(), Many, One, true)]);
        // A Nat defaults to ω; writing 1 asks for at most one use.
        assert_eq!(census_of("(def (main) Nat (let (1 n 3) (+ n n)))"), vec![("n".into(), Many, One, true)]);
        assert_eq!(census_of("(def (main) Nat ((fn (1 y Nat) (+ y y)) 3))"), vec![("y".into(), Many, One, true)]);
        assert_eq!(census_of("(def (main) Nat (let (1 n 3) (if true n n)))"), vec![]);
    }

    // Step 3 of `work/quantities.md` §7: one rejected program per rule of §2 and §3.
    #[test]
    fn a_binder_used_more_than_its_quantity_is_rejected() {
        // §2, a sequence adds: an Array defaults to 1, and two uses that both run are too many.
        let e = error("(def (f (xs Array)) Nat (+ (len xs) (len xs))) (def (main) Nat 0)");
        assert!(e.contains("`xs` has quantity 1 but is used more than once"), "{e}");
        assert!(e.contains("help: mark it ω"), "{e}");
        assert_eq!(e.lines().filter(|l| l.trim_end().ends_with("`xs`")).count(), 2, "both uses are listed: {e}");
        // A written 1 on a type that defaults to ω.
        let e = error("(def (main) Nat (let (1 n 3) (+ n n)))");
        assert!(e.contains("`n` has quantity 1"), "{e}");
        // A λ's binder.
        assert!(error("(def (main) Nat ((fn (1 y Nat) (+ y y)) 3))").contains("`y` has quantity 1"));
        // §1, quantity 0: used only in types, never at run time.
        let e = error("(def (main) Nat (let (0 n 3) n))");
        assert!(e.contains("`n` has quantity 0 but is used at run time"), "{e}");
    }

    #[test]
    fn branches_join_and_shadowing_stops_the_count() {
        // §2, branches join: one use in each arm is one use.
        ok("(def (f (xs Array) (b Bool)) Nat (if b (len xs) (len xs))) (def (main) Nat 0)");
        ok("(def (main) Nat (let (1 n 3) (if true n n)))");
        // A use under a binder that shadows xs is not a use of xs.
        ok("(def (f (xs Array)) Nat (+ (len xs) (let (xs 0) (+ xs xs)))) (def (main) Nat 0)");
        // ω allows it, in either spelling.
        ok("(def (f (ω xs Array)) Nat (+ (len xs) (len xs))) (def (main) Nat 0)");
        ok("(def (f (w xs Array)) Nat (+ (len xs) (len xs))) (def (main) Nat 0)");
    }

    #[test]
    fn omega_needs_a_copyable_type() {
        // §3: console streams can't be shared.
        let e = error("(def (main (ω s Stream)) Nat 0)");
        assert!(e.contains("`s` is marked ω, but a Stream can't be shared"), "{e}");
        // A data type is copyable only if every field is: a field holding a stream makes it not.
        let e = error("(data Plug (Wrap Stream)) (def (f (ω p Plug)) Nat 0) (def (main) Nat 0)");
        assert!(e.contains("a Plug can't be shared"), "{e}");
        // Recursive data with copyable fields is copyable.
        ok("(data L (Nil) (Cons Nat L)) (def (f (ω l L)) Nat 0) (def (main) Nat 0)");
        // A function parameter may be ω; its call sites are checked instead (below).
        ok("(def (f (ω g (-> Nat Nat))) Nat (g (g 1))) (def (main) Nat 0)");
        // Inside a pair the checker can't see the function, so ω is rejected there.
        let e = error("(def (f (ω p (Pair (-> Nat Nat) Nat))) Nat 0) (def (main) Nat 0)");
        assert!(e.contains("can't be shared: its values can hold a closure"), "{e}");
    }

    // Step 4: a function shared with ω must be a function pointer, never a closure.
    #[test]
    fn a_shared_function_must_be_a_pointer() {
        let twice = "(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))\n(def (inc (x Nat)) Nat (+ x 1))\n";
        let main = |body: &str| format!("{twice}(def (main) Nat {body})");
        // Pointers: a definition, a λ that captures nothing, a local that holds a pointer.
        ok(&main("(twice inc 1)"));
        ok(&main("(twice (fn (x Nat) (+ x x)) 1)"));
        ok(&main("(let (ω g inc) (+ (g 1) (twice g 1)))"));
        ok(&format!("{twice}(def (go (ω h (-> Nat Nat))) Nat (twice h 1)) (def (main) Nat (go inc))"));
        // Closures: a λ that captures a variable, and a partial application.
        let e = error(&main("(let (y 4) (twice (fn (x Nat) (+ x y)) 1))"));
        assert!(e.contains("`twice` shares its parameter `f`, so it needs a function pointer"), "{e}");
        let add = "(def (add (a Nat) (b Nat)) Nat (+ a b))\n";
        assert!(error(&format!("{add}{}", main("(twice (add 5) 1)"))).contains("needs a function pointer"));
        // A local function that isn't itself shared is not known to be a pointer.
        assert!(error(&main("(let (g inc) (twice g 1))")).contains("needs a function pointer"));
        // A shared `let` checks its value.
        ok(&main("(let (ω g (fn (x Nat) (+ x 1))) (g (g 1)))"));
        let e = error(&main("(let (y 4) (let (ω g (fn (x Nat) (+ x y))) (g (g 1))))"));
        assert!(e.contains("`g` is marked ω, but its value may be a closure"), "{e}");
        // A λ's parameter can't be shared: its callers are unknown.
        let e = error(&main("((fn (ω g (-> Nat Nat)) (g (g 1))) inc)"));
        assert!(e.contains("a fn's parameter can't share a function"), "{e}");
        // Nor can a part of a pair taken apart with `let`.
        let e = error(&main("(let (ω (g h) (pair inc inc)) (g (g 1)))"));
        assert!(e.contains("a function can be shared only as a definition's parameter or a `let`"), "{e}");
        // A definition without parameters is evaluated where it is used, and may give a closure.
        let k = "(def (k) (-> Nat Nat) (let (y 4) (fn (x Nat) (+ x y))))\n";
        assert!(error(&format!("{k}{}", main("(twice k 1)"))).contains("needs a function pointer"));
        // `twice` can't be passed around without its function, since then nothing checks it.
        let e = error(&main("(let (t twice) (t inc 1))"));
        assert!(e.contains("`twice` shares its parameter `f`, so it must be called with that argument given: apply it to at least 1 argument here"), "{e}");
        ok(&main("(let (t (twice inc)) (t 1))"));
    }

    #[test]
    fn an_unknown_quantity_is_an_error() {
        assert!(error("(def (f (two x Nat)) Nat x) (def (main) Nat 0)").contains("`two` on `x` is not a quantity"));
        assert!(error("(def (main) Nat (let (2 n 3) n))").contains("`2` on `n` is not a quantity"));
    }

    #[test]
    fn checks_recursive_programs() {
        ok("
            (def (fib (n Nat)) Nat
              (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
            (def (main) Nat (fib 10))
        ");
        // Definitions can refer to ones defined later.
        ok("
            (def (main) Bool (even 10))
            (def (even (n Nat)) Bool (match n (0 true) (n (odd (- n 1)))))
            (def (odd (n Nat)) Bool (match n (0 false) (n (even (- n 1)))))
        ");
    }

    #[test]
    fn checks_functions_and_pairs() {
        let twice = "(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))\n";
        ok(&format!("{twice}{}", body("Nat", "(twice (fn (y Nat) (+ y 1)) 3)")));
        // Applying a definition to fewer arguments than it has gives a function.
        ok(&format!("{twice}{}", body("(-> Nat Nat)", "(twice (fn (y Nat) y))")));
        ok(&body("(Pair Nat Bool)", "(pair 1 (< 1 2))"));
        ok(&body("Nat", "(let ((a b) (pair 1 true)) (if b a 0))"));
        ok(&body("Nat", "(get (array 3) 0)"));
        ok(&body("Nat", "(get (set (array 2 0) 1 4) 1)"));
        ok(&body("(Pair Nat Nat)", "(let ((v a) (pop (push (array 0 0) 3))) (pair v (len a)))"));
        ok("(def (f (a Array)) Nat (len a))\n(def (main) Nat (f (array 1 0)))");
        ok(&body("Stream", "(link 1 (link 2 (end)))"));
        ok("(def (main (in Stream)) Stream (link 0 in))");
        ok("(def (main (in Stream)) Nat (let ((x xs) in) x))");
        ok(&body("String", "(cat \"ab\" \"é\")"));
        ok(&body("Nat", "(len \"é\")"));
        ok(&body("Nat", "(get \"é\" 0)"));
        ok(&body("Stream", "(print 1 (print 2))"));
        ok("(def (main (in Stream)) Stream (let ((n s) (read in)) (print (+ n 1) s)))");
        ok(&body("Lines", "(println \"hi\" (println \"there\"))"));
        ok("(def (main (in Lines)) Lines (let ((s _) (readln in)) (println (cat s \"!\"))))");
        ok("(def (main) Lines (end))");
        ok(&body("Nat", "(min 4 (max 1 2))"));
        ok(&body("Bool", "(let (x true) (== x false))"));
    }

    #[test]
    fn markers_are_ignored() {
        ok(&body("Nat", "(mark (anything (at all)) (+ 1 (mark x 2)))"));
        assert!(error(&body("Nat", "(mark x true)")).contains("expected Nat, found Bool"));
    }

    #[test]
    fn locals_shadow() {
        ok(&body("Bool", "(let (x 1) (let (x true) x))"));
        ok("(def (f (n Nat)) Nat n)\n(def (main) Bool (let (f true) f))");
    }

    #[test]
    fn errors() {
        assert!(error(&body("Nat", "x")).contains("1:17: `x` is not defined"));
        assert!(error(&body("Nat", "(+ 1 true)")).contains("1:22: expected Nat, found Bool"));
        assert!(error(&body("Nat", "true")).contains("expected Nat, found Bool"));
        assert!(error(&body("Nat", "(1 2)")).contains("this is applied to an argument, but its type is Nat"));
        assert!(error(&body("Nat", "(if 1 2 3)")).contains("expected Bool, found Nat"));
        assert!(error(&body("Nat", "(if true 2 false)")).contains("expected Nat, found Bool"));
        assert!(error(&body("Nat", "(match true (0 1) (n n))")).contains("expected Nat, found Bool"));
        assert!(error(&body("Nat", "(match 3 (0 true) (n n))")).contains("expected Nat, found Bool"));
        assert!(error(&body("Nat", "(let ((a b) 1) a)")).contains("can be taken apart"));
        assert!(error(&body("Stream", "(link (end) (end))")).contains("expected Nat, found Stream"));
        assert!(error(&body("Nat", "(let ((a a) (pair 1 2)) a)")).contains("`a` is bound twice"));
        assert!(error(&body("Bool", "(== (pair 1 2) (pair 1 2))"))
            .contains("`==` compares a Nat, a W32, a Bool or a String"));
        assert!(error(&body("Nat", "(len 1)")).contains("expected an Array or a String, found Nat"));
        assert!(error(&body("Nat", "(get (array 1 true) 0)")).contains("expected Nat, found Bool"));
        assert!(error(&body("Array", "(push (array 1 0) (array 0 0))")).contains("expected Nat, found Array"));
        assert!(error(&body("Nat", "((fn (x Bool) 1) 2)")).contains("expected Bool, found Nat"));
        assert!(error("(def (f) Nat 1)\n(def (f) Nat 2)").contains("2:1: `f` is defined twice"));
        assert!(error("(def (f (x Nat) (x Nat)) Nat x)").contains("parameter `x` of `f` appears twice"));
        let input = "`main`'s parameters are its input, so each must be a Stream, Lines, or data";
        assert!(error("(def (main (f (-> Nat Nat))) Nat (f 1))").contains(input));
        assert!(error("(def (main (a Array)) Nat (len a))").contains(input));
        assert!(error("(data F (Wrap (-> Nat Nat)))\n(def (main (x F)) Nat 1)").contains(input));
        // A vector's length must be written: the file can't choose it (`work/file-input.md` §6, item 3).
        assert!(error("(def (main (? n Nat) (v (Vec n Nat))) Nat 1)").contains(input));
        assert!(error("(def (main (? A Type) (x A)) Nat 1)").contains(input));
        ok("(data L (Nil) (Cons Nat L)) (def (main (x Nat) (p (Pair Bool String)) (l L) (v (Vec 2 W32))) Nat x)");
    }

    // `id` and `first` are generic in the length n.
    const GENERIC: &str = "
        (def (id (? n Nat) (v (Vec n Nat))) (Vec n Nat) v)
        (def (len2 (? n Nat) (? m Nat) (p (Pair (Vec n Nat) (Vec m Nat)))) (Pair (Vec m Nat) (Vec n Nat))
          (let ((a b) p) (pair b a)))
    ";

    #[test]
    fn vectors_of_known_length_are_nested_pairs() {
        ok(&body("(Pair Nat (Pair Nat Nat))", "(vec 1 2 3)"));
        ok(&body("(Vec 3 Nat)", "(pair 1 (pair 2 3))"));
        ok(&body("Nat", "(vec 7)"));
        ok(&body("(Vec 2 (Vec 2 Bool))", "(vec (vec true false) (pair true true))"));
        assert!(error(&body("(Vec 2 Nat)", "(vec 1 2 3)")).contains("expected (Vec 2 Nat), found (Vec 3 Nat)"));
        assert!(error(&body("Nat", "(vec 1 true)")).contains("expected Nat, found Bool"));
    }

    #[test]
    fn implicit_parameters_are_inferred() {
        // From a vector, from nested pairs, and from a plain Nat, which is a vector of 1.
        ok(&format!("{GENERIC} {}", body("(Vec 3 Nat)", "(id (vec 1 2 3))")));
        ok(&format!("{GENERIC} {}", body("(Vec 2 Nat)", "(id (pair 1 2))")));
        ok(&format!("{GENERIC} {}", body("Nat", "(id 5)")));
        ok(&format!("{GENERIC} {}", body("(Pair Nat (Vec 2 Nat))", "(len2 (pair (vec 1 2) 3))")));
        // A generic definition can call another, and itself, at its own length.
        ok("(def (twice (? n Nat) (v (Vec n Nat))) (Vec n Nat) (twice (twice v)))");
        // The result of a generic call can be sorted, because its length is known by then.
        ok(&format!("{GENERIC} {}", body("(Vec 3 Nat)", "(sort (id (vec 3 1 2)))")));
    }

    #[test]
    fn implicit_parameters_are_checked() {
        let generic = |t: &str, e: &str| format!("{GENERIC} {}", body(t, e));
        assert!(error(&generic("(Vec 2 Nat)", "(id (vec 1 2 3))")).contains("expected (Vec 2 Nat), found (Vec 3 Nat)"));
        assert!(error(&generic("Bool", "(id true)")).contains("expected (Vec ?0 Nat), found Bool"));
        // Used as a value and never applied, nothing determines n.
        assert!(error(&generic("Nat", "(let (f id) 0)")).contains("can't infer the implicit parameter `n` of `id`"));
        assert!(error("(def (f (? n Nat) (x Nat)) Nat x)").contains("`n` of `f` must be a length in a parameter's type"));
        assert!(error("(def (f (v (Vec n Nat))) Nat 0)").contains("`n` is not an implicit parameter"));
        assert!(error("(def (f (? n Nat) (? n Nat) (v (Vec n Nat))) Nat 0)").contains("`n` of `f` appears twice"));
        // n has count 0: it can be a length in a type, but not a value.
        assert!(error("(def (f (? n Nat) (v (Vec n Nat))) Nat n)").contains("`n` is not defined"));
        // Inside the generic definition the length is unknown, so a vector can't be taken apart
        // there without a match on n. It can be sorted: specialization gives each copy its length.
        let take_apart = "(def (f (? n Nat) (v (Vec n Nat))) Nat (let ((a b) v) a))";
        assert!(error(take_apart).contains("only a vector known to have 2 or more values"));
        ok("(def (f (? n Nat) (v (Vec n Nat))) (Vec n Nat) (sort v))");
        // A match whose arms start at 1 is on a length.
        assert!(error(&body("Nat", "(match k (1 0) (m 1))")).contains("`k` is not a length here"));
        assert!(error(&body("Bool", "(sort true)")).contains("sorts a vector of Nats"));
    }

    // Definitions generic in a length of the form n + 1, which every vector of 2 or more has.
    const LISTS: &str = "
        (def (cons (? n Nat) (x Nat) (v (Vec n Nat))) (Vec (+ n 1) Nat) (pair x v))
        (def (head (? n Nat) (v (Vec (+ n 1) Nat))) Nat (let ((a _) v) a))
        (def (tail (? n Nat) (v (Vec (+ n 1) Nat))) (Vec n Nat) (let ((_ rest) v) rest))
    ";

    #[test]
    fn lengths_can_be_sums() {
        let lists = |t: &str, e: &str| format!("{LISTS} {}", body(t, e));
        ok(&lists("(Vec 4 Nat)", "(cons 5 (vec 3 1 2))"));
        ok(&lists("Nat", "(head (vec 1 2 3))"));
        ok(&lists("(Vec 2 Nat)", "(tail (vec 1 2 3))"));
        // n + 1 = 4 gives n = 3, so the tail's length is known and it can be sorted.
        ok(&lists("(Vec 3 Nat)", "(sort (tail (cons 9 (vec 3 1 2))))"));
        // Inside generic definitions: n + 2 against ?0 + 1 gives ?0 = n + 1, and so on.
        ok(&format!("{LISTS} (def (second (? n Nat) (v (Vec (+ n 2) Nat))) Nat (head (tail v)))"));
        ok(&format!("{LISTS} (def (f (? n Nat) (v (Vec n Nat))) Nat (head (cons 1 v)))"));
        ok(&format!("{LISTS} (def (g (? n Nat) (v (Vec n Nat))) Nat (head (pair 0 v)))"));
        // A term can repeat: (+ n n) is twice n. (This one recurses forever; it is only checked.)
        ok("(def (two (? n Nat) (v (Vec n Nat))) (Vec (+ n n) Nat) (two v))");
    }

    #[test]
    fn lengths_that_are_sums_are_checked() {
        let lists = |t: &str, e: &str| format!("{LISTS} {}", body(t, e));
        // Every length is at least 1, so `head` needs 2 or more values.
        assert!(error(&lists("Nat", "(head 5)")).contains("expected (Vec (+ ?0 1) Nat), found Nat"));
        assert!(error(&lists("Nat", "(head (vec 5))"))
            .contains("this vector has 1 value, but at least 2 are needed here, since every length is at least 1"));
        // n + m = 3 has more than one solution, so it has none here.
        let both = "(def (both (? n Nat) (? m Nat) (v (Vec (+ n m) Nat))) Nat 0)";
        assert!(error(&format!("{both} {}", body("Nat", "(both (vec 1 2 3))"))).contains("expected (Vec (+ ?0 ?1) Nat)"));
        // n + m is at least 2, but taking one value off would leave n + m - 1, which is not a length.
        let take_apart = "(def (f (? n Nat) (? m Nat) (v (Vec (+ n m) Nat))) Nat (let ((a _) v) a))";
        assert!(error(take_apart).contains("only a vector known to have 2 or more values"));
        assert!(parse("(def (f (v (Vec (+ 0 0) Nat))) Nat 0)").unwrap_err().0.contains("a vector has at least one value"));
    }

    #[test]
    fn a_lambda_takes_its_type_from_around_it() {
        // From a parameter, a result type, a pair, the arms of an `if` or a `match`, a `let`'s body,
        // a vector's element type, and an outer λ.
        ok("(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x))) (def (main) Nat (twice (fn y (+ y 1)) 3))");
        ok(&body("(-> Nat Nat)", "(fn x (+ x 1))"));
        ok(&body("(Pair (-> Nat Nat) Bool)", "(pair (fn x x) true)"));
        ok("(def (pick (b Bool)) (-> Nat Nat) (if b (fn x (+ x 1)) (fn x x)))");
        ok("(def (pick (n Nat)) (-> Nat Nat) (match n (0 (fn x x)) (k (fn x (+ x k)))))");
        ok(&body("(-> Nat Nat)", "(let (k 2) (fn x (+ x k)))"));
        ok(&body("(Vec 2 (-> Nat Nat))", "(vec (fn x x) (fn x (+ x 1)))"));
        ok(&body("(-> Nat (-> Bool Nat))", "(fn x (fn b (if b x 0)))"));
        // An annotation still works, and must agree.
        ok(&body("(-> Nat Nat)", "(fn (x Nat) x)"));
        assert!(error(&body("(-> Nat Nat)", "(fn (x Bool) 1)")).contains("this λ's parameter is a Bool, but a Nat is expected"));
        // With nothing around it to say, a λ needs its annotation.
        assert!(error(&body("Nat", "(let (f (fn x x)) (f 1))")).contains("the type of `x` is not known here"));
    }

    #[test]
    fn an_expected_type_solves_implicit_parameters() {
        // `app`'s result is unified with the expected (Vec 3 Nat) before its arguments are checked,
        // so n is 3 when the λ is checked, and `(sort w)` knows its length.
        let app = "(def (app (? n Nat) (f (-> (Vec n Nat) (Vec n Nat))) (v (Vec n Nat))) (Vec n Nat) (f v))";
        ok(&format!("{app} {}", body("(Vec 3 Nat)", "(app (fn w (sort w)) (vec 3 1 2))")));
        // Without an expected type the arguments are checked in order, and the λ comes before the
        // vector that says how long w is. That is still fine for `sort`, whose length is only
        // settled at the end of the definition.
        let later = body("(Vec 3 Nat)", "(let (r (app (fn w (sort w)) (vec 3 1 2))) r)");
        ok(&format!("{app} {later}"));
    }

    #[test]
    fn signatures_are_curried() {
        let defs = parse("(def (f (x Nat) (b Bool)) Nat x)").unwrap().defs;
        assert_eq!(signature(&defs[0]).to_string(), "(-> Nat (-> Bool Nat))");
    }

    #[test]
    fn type_errors_name_sugar_markers() {
        let err = error(&body("Nat", "(mark (sort 2) (min true 1))"));
        assert!(
            err.contains("in expansion of (sort 2)") && err.contains("expected"),
            "{err}"
        );
        let err = error(&body("Nat", "(mark (>) (< true 1))"));
        assert!(err.contains("in expansion of (>)"), "{err}");
        // Nested markers list outermost first.
        let err = error(&body(
            "Nat",
            "(mark (cond) (if (mark (not) (== 1 false)) 0 1))",
        ));
        assert!(
            err.contains("in expansion of (cond) → (not)") || err.contains("in expansion of (cond)"),
            "{err}"
        );
    }

    #[test]
    fn hyphenated_names_check() {
        ok("
            (def (alpha-beta (n Nat)) Nat n)
            (def (main) Nat (alpha-beta 1))
        ");
    }
}
