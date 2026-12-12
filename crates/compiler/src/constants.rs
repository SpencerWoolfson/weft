//! Compiler stage, after deferred macros and before lowering: specialize constant arguments
//! (runtime-notes §9, "Programs over lots of data").
//!
//! **An invariant parameter** is one that every recursive call passes back unchanged: in
//! `(def (cross (a Array) (j Nat) (p Nat) (n Nat)) … (cross (set a j 1) (+ j p) p n) …)`, `p` and `n`
//! are invariant. A loop pays for such a parameter on every step: it is passed in each call and
//! copied by a `DUP` wherever it is used twice.
//!
//! **A call that passes a literal for an invariant parameter** gets a copy of the definition with
//! that parameter removed and the literal put in its place: `(cross a 0 1 1000)` becomes
//! `(cross.c3_1000 a 0 1)`. The copy's own calls are rewritten the same way, so its recursive call
//! goes to itself, and a literal it now passes to another definition specializes that one in turn.
//! Copy names contain `.`, which a source name can't, so they can't clash with the program's own.
//!
//! Only `Nat` and `Bool` literals are specialized. Literals never come from anywhere but the source,
//! so the copies are finite; `MAX_COPIES` per definition still bounds the code a program with many
//! different literals can grow. When every parameter is fixed, the copy still keeps one unused `_`
//! parameter and each call passes `#0u` for it: a true nullary `@f ~ r` would put `r` on both the
//! root and a redex side, which assemble rejects (Spencer, 2026-11-13: broader constants). The
//! evaluator runs the program before this stage, so the end-to-end tests check it.

use std::collections::HashMap;

use lang::{Def, Expr, ExprKind, Pattern, Type};

// More copies of one definition than this, and its calls are left as they are.
const MAX_COPIES: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Lit {
    Nat(u32),
    Bool(bool),
}

impl Lit {
    fn of(e: &Expr) -> Option<Lit> {
        match &e.kind {
            ExprKind::Nat(n) => Some(Lit::Nat(*n)),
            ExprKind::Bool(b) => Some(Lit::Bool(*b)),
            ExprKind::Mark(_, inner) => Lit::of(inner),
            _ => None,
        }
    }

    fn expr(&self) -> ExprKind {
        match self {
            Lit::Nat(n) => ExprKind::Nat(*n),
            Lit::Bool(b) => ExprKind::Bool(*b),
        }
    }
}

// Which parameters a copy fixes, by position in the original definition, and to what.
type Key = Vec<(usize, Lit)>;

// Rewrites every call that can use a copy, and adds the copies after the definitions.
pub fn constants(defs: Vec<Def>) -> Vec<Def> {
    let mut s = Specializer {
        invariant: defs.iter().map(|d| (d.name.clone(), invariant_params(d))).collect(),
        originals: defs.iter().map(|d| (d.name.clone(), d.clone())).collect(),
        made: HashMap::new(),
        copies: HashMap::new(),
        queue: Vec::new(),
    };
    let mut out = Vec::new();
    for mut def in defs {
        let mut locals = params(&def);
        s.rewrite(&mut def.body, &mut locals);
        out.push(def);
    }
    // Rewriting a copy can ask for more copies, which join the queue.
    let mut next = 0;
    while next < s.queue.len() {
        let (f, key, name) = s.queue[next].clone();
        let mut copy = s.copy(&f, &key, name);
        let mut locals = params(&copy);
        s.rewrite(&mut copy.body, &mut locals);
        out.push(copy);
        next += 1;
    }
    out
}

struct Specializer {
    invariant: HashMap<String, Vec<bool>>, // per definition, per parameter
    originals: HashMap<String, Def>,
    made: HashMap<(String, Key), String>, // the copy made for each key
    copies: HashMap<String, usize>,       // how many copies of each definition
    queue: Vec<(String, Key, String)>,    // copies to build: definition, key, name
}

impl Specializer {
    fn rewrite(&mut self, e: &mut Expr, locals: &mut Vec<String>) {
        lang::deep(|| self.rewrite_node(e, locals))
    }

    fn rewrite_node(&mut self, e: &mut Expr, locals: &mut Vec<String>) {
        if !matches!(e.kind, ExprKind::App(..)) {
            each_child(e, |child, bound| {
                let depth = locals.len();
                locals.extend(bound.iter().cloned());
                self.rewrite(child, locals);
                locals.truncate(depth);
            });
            return;
        }
        // A call: take the chain `(((f a) b) c)` apart into its head and arguments.
        let pos = e.pos;
        let (mut head, mut args) = unapply(std::mem::replace(e, Expr { kind: ExprKind::End, pos }));
        if !matches!(head.kind, ExprKind::Var(..)) {
            self.rewrite(&mut head, locals);
        }
        for a in &mut args {
            self.rewrite(a, locals);
        }
        if let ExprKind::Var(f, lengths) = &head.kind
            && !locals.contains(f)
            && let Some(key) = self.key(f, &args)
            && let Some(name) = self.copy_name(f, &key)
        {
            let all_fixed = key.len() == self.originals[f].params.len();
            head = Expr { kind: ExprKind::Var(name, lengths.clone()), pos: head.pos };
            let fixed: Vec<usize> = key.iter().map(|(i, _)| *i).collect();
            // Drop fixed params; any args past the original arity stay (they apply the result).
            args = args.into_iter().enumerate().filter(|(i, _)| !fixed.contains(i)).map(|(_, a)| a).collect();
            // The copy kept a dummy `_` (see `copy`). Put `#0u` in the copy's only parameter
            // slot, before surplus args: `((f 1 2) 3)` → `((f.c 0) 3)`, not `((f.c 3) 0)`.
            if all_fixed {
                args.insert(0, Expr { kind: ExprKind::Nat(0), pos });
            }
        }
        *e = args.into_iter().fold(head, |f, a| Expr { kind: ExprKind::App(Box::new(f), Box::new(a)), pos });
    }

    // The literals a call to f passes for f's invariant parameters, when it passes all of f's
    // arguments. Every such literal may be baked in, including when that removes every parameter.
    fn key(&self, f: &str, args: &[Expr]) -> Option<Key> {
        let invariant = self.invariant.get(f)?;
        if args.len() < invariant.len() {
            return None;
        }
        let key: Key = (0..invariant.len())
            .filter(|&i| invariant[i])
            .filter_map(|i| Lit::of(&args[i]).map(|lit| (i, lit)))
            .collect();
        (!key.is_empty()).then_some(key)
    }

    // The copy of f for key, asking for it to be built if it is new.
    fn copy_name(&mut self, f: &str, key: &Key) -> Option<String> {
        if let Some(name) = self.made.get(&(f.to_string(), key.clone())) {
            return Some(name.clone());
        }
        let count = self.copies.entry(f.to_string()).or_default();
        if *count >= MAX_COPIES {
            return None;
        }
        *count += 1;
        let mut name = format!("{f}.c");
        for (i, lit) in key {
            let lit = match lit {
                Lit::Nat(n) => n.to_string(),
                Lit::Bool(b) => b.to_string(),
            };
            name.push_str(&format!("{i}_{lit}"));
            name.push('_');
        }
        name.pop();
        self.made.insert((f.to_string(), key.clone()), name.clone());
        self.queue.push((f.to_string(), key.clone(), name.clone()));
        Some(name)
    }

    // The original definition f with the parameters key fixes put in as literals and removed.
    fn copy(&self, f: &str, key: &Key, name: String) -> Def {
        let mut def = self.originals[f].clone();
        def.name = name;
        for (i, lit) in key {
            let x = def.params[*i].0.clone();
            substitute(&mut def.body, &x, lit);
        }
        let fixed: Vec<usize> = key.iter().map(|(i, _)| *i).collect();
        def.params = def.params.into_iter().enumerate().filter(|(i, _)| !fixed.contains(i)).map(|(_, p)| p).collect();
        // Unused; emit turns it into `*` so `@f ~ (#0u r)` annihilates and links the body to `r`.
        if def.params.is_empty() {
            def.params.push(("_".into(), Type::Nat));
        }
        def
    }
}

// Which of def's parameters are invariant: every use of def's name is a call with all its
// arguments, and each of those calls passes the parameter itself in its own position.
fn invariant_params(def: &Def) -> Vec<bool> {
    let params = params(def);
    let mut invariant = vec![true; params.len()];
    if !params.contains(&def.name) {
        let mut body = def.body.clone();
        check(&mut body, &def.name, &params, &mut Vec::new(), &mut invariant);
    }
    invariant
}

// Walks e for uses of f. `rebound` holds the names bound inside the definition, which hide its
// parameters and its own name.
fn check(e: &mut Expr, f: &str, params: &[String], rebound: &mut Vec<String>, invariant: &mut [bool]) {
    lang::deep(|| check_node(e, f, params, rebound, invariant))
}

fn check_node(e: &mut Expr, f: &str, params: &[String], rebound: &mut Vec<String>, invariant: &mut [bool]) {
    if matches!(e.kind, ExprKind::App(..)) {
        let (head, mut args) = arguments(e);
        if names(head, f, rebound) && args.len() >= params.len() {
            for (i, x) in params.iter().enumerate() {
                let passed = matches!(&args[i].kind, ExprKind::Var(y, _) if y == x) && !rebound.contains(x);
                invariant[i] &= passed;
            }
        } else if names(head, f, rebound) {
            invariant.iter_mut().for_each(|b| *b = false); // a partial application
        } else {
            check(head, f, params, rebound, invariant);
        }
        for a in &mut args {
            check(a, f, params, rebound, invariant);
        }
        return;
    }
    if names(e, f, rebound) {
        invariant.iter_mut().for_each(|b| *b = false); // used as a value: called with anything
        return;
    }
    each_child(e, |child, bound| {
        let depth = rebound.len();
        rebound.extend(bound.iter().cloned());
        check(child, f, params, rebound, invariant);
        rebound.truncate(depth);
    });
}

// Whether e is the definition's own name f, not hidden by a binder.
fn names(e: &Expr, f: &str, rebound: &[String]) -> bool {
    matches!(&e.kind, ExprKind::Var(x, _) if x == f) && !rebound.iter().any(|y| y == f)
}

// Replaces the variable x by lit, except where a binder hides it.
fn substitute(e: &mut Expr, x: &str, lit: &Lit) {
    lang::deep(|| {
        if matches!(&e.kind, ExprKind::Var(y, _) if y == x) {
            e.kind = lit.expr();
            return;
        }
        each_child(e, |child, bound| {
            if !bound.iter().any(|y| y == x) {
                substitute(child, x, lit);
            }
        });
    })
}

fn params(def: &Def) -> Vec<String> {
    def.params.iter().map(|(x, _)| x.clone()).collect()
}

// A call `(((f a) b) c)` as its head and its arguments, taken apart.
fn unapply(mut e: Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    while let ExprKind::App(f, a) = e.kind {
        args.push(*a);
        e = *f;
    }
    args.reverse();
    (e, args)
}

// The head and arguments of a call, borrowed in place. It used to clone the call, which copied
// the whole subtree at every application `check` visited: quadratic on nested calls.
fn arguments(e: &mut Expr) -> (&mut Expr, Vec<&mut Expr>) {
    let mut args = Vec::new();
    let mut e = e;
    // Test with a shared borrow, then take the mutable one. `while let … = &mut e.kind` is
    // rejected: today's borrow checker can't see that the borrow made by the last, failed match
    // ends before `e` is returned (it is the case its successor, Polonius, is meant to accept).
    while matches!(e.kind, ExprKind::App(..)) {
        let ExprKind::App(f, a) = &mut e.kind else { unreachable!() };
        args.push(&mut **a);
        e = f;
    }
    args.reverse();
    (e, args)
}

// Calls f on each sub-expression of e, with the names e binds around it.
fn each_child(e: &mut Expr, mut f: impl FnMut(&mut Expr, &[String])) {
    use ExprKind::*;
    match &mut e.kind {
        Var(..) | Nat(_) | W32(_) | Bool(_) | Str(_) | End => {}
        Cat(a, b) | App(a, b) | Pair(a, b) | Op(_, a, b) | Link(a, b) | Print(a, b) | PrintLn(a, b) => {
            f(a, &[]);
            f(b, &[]);
        }
        Read(a) | ReadLn(a) | Mark(_, a) | SortVec(a, _, _) | TopVec(_, a, _, _) => f(a, &[]),
        Fn(_, x, _, body) => f(body, std::slice::from_ref(x)),
        Let(_, pattern, value, body) => {
            f(value, &[]);
            let names = match pattern {
                Pattern::Name(x) => vec![x.clone()],
                Pattern::Pair(x, y) => vec![x.clone(), y.clone()],
            };
            f(body, &names);
        }
        Array(_, xs) | Vec(xs) => xs.iter_mut().for_each(|x| f(x, &[])),
        If(c, then, otherwise) => {
            f(c, &[]);
            f(then, &[]);
            f(otherwise, &[]);
        }
        Match(scrutinee, arms, binder, default) => {
            f(scrutinee, &[]);
            arms.iter_mut().for_each(|a| f(a, &[]));
            f(default, std::slice::from_ref(binder));
        }
        MatchAdt(scrutinee, arms) => {
            f(scrutinee, &[]);
            for arm in arms {
                f(&mut arm.body, &arm.binders);
            }
        }
        // Decided by specialization before this stage; kept for completeness.
        MatchLength(_, arms, binder, default) => {
            arms.iter_mut().for_each(|a| f(a, &[]));
            f(default, std::slice::from_ref(binder));
        }
    }
}
