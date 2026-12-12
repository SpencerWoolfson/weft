//! Random testing (runtime-notes §11, item 1): generate well-typed programs, compile them, run them
//! on both runtimes, and compare the results with the reference evaluator.
//!
//! **The generated programs always terminate and never subtract past 0,** so the evaluator and the
//! net must agree on every one of them (`eval.rs`). Three restrictions give this:
//! - A definition calls definitions generated before it, and itself only on a smaller measure. A
//!   recursive definition's first parameter, a Nat, is its measure. It can call itself only in the
//!   default arm of a `match` on the measure with k ≥ 1 literal arms, where the default's binder m
//!   is at least k, and only as `(f (- m j) …)` with j from 1 to k.
//! - Calls of a recursive definition from outside it give the measure as a literal from 0 to 8. A
//!   recursive definition passed as a value can still get a large one, so `check_seed` first runs
//!   the evaluator with limits, and skips the program if it goes past them.
//! - `-` appears only as `(- n k)`, where `n` is the default binder of a `match` with at least k
//!   literal arms, so `n` is at least k. Or as `(- e 0)`.
//!
//! Each seed gives one program. A failure prints its seed and its source, and `one_seed` runs a
//! single seed again.

mod common;

use elaborator::ast::{self, ArrayForm, Def, Expr, ExprKind, Mode, Op, Pattern, Type, WordOp};
use elaborator::eval::{self, Limits};

// SplitMix64: a small pseudo-random generator, written out so that the tests need no dependency.
// The same seed always gives the same program.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    // A number from 0 to n - 1.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

// A variable in scope. at_least is a lower bound on its value, known when it is a Nat. used says
// whether it has been used already: a variable whose type holds a function has quantity 1, so the
// generator uses it at most once (`work/quantities.md` §7, steps 3 and 4).
struct Local {
    name: String,
    ty: Type,
    at_least: u32,
    used: bool,
}

// Whether t holds a function anywhere, so that its default quantity is 1.
fn has_fun(t: &Type) -> bool {
    match t {
        Type::Fun(..) => true,
        Type::Pair(a, b) => has_fun(a) || has_fun(b),
        Type::Vec(_, a) => has_fun(a),
        _ => false,
    }
}

// A definition: its name, its curried type, and whether it is recursive.
#[derive(Clone)]
struct Global {
    name: String,
    ty: Type,
    recursive: bool,
}

struct Gen {
    rng: Rng,
    fresh: usize, // the number of the next variable name
    globals: Vec<Global>,
    locals: Vec<Local>,
    // While a recursive definition is generated: the definition, the names whose value is its
    // measure (the parameter and the default binders of matches on it), the binders it can call
    // itself on with how much smaller, and how many times it calls itself so far.
    current: Option<Global>,
    measures: Vec<String>,
    smaller: Vec<(String, u32)>,
    self_calls: u32,
}

// Most times a recursive definition calls itself. Two is enough for tree recursion, like fib's.
const MAX_SELF_CALLS: u32 = 2;

// The ways to get a value of type ty from a function of type t: the argument types, for each number
// of arguments that works, starting with none.
fn ways(mut t: &Type, ty: &Type) -> Vec<Vec<Type>> {
    let (mut ways, mut args) = (Vec::new(), Vec::new());
    loop {
        if t == ty {
            ways.push(args.clone());
        }
        let Type::Fun(a, b) = t else { return ways };
        args.push((**a).clone());
        t = b;
    }
}

fn expr(kind: ExprKind) -> Expr {
    Expr { kind, pos: 0 }
}

fn fun(a: Type, b: Type) -> Type {
    Type::Fun(Box::new(a), Box::new(b))
}

fn pair(a: Type, b: Type) -> Type {
    Type::Pair(Box::new(a), Box::new(b))
}

fn app(f: Expr, a: Expr) -> Expr {
    expr(ExprKind::App(Box::new(f), Box::new(a)))
}

impl Gen {
    fn name(&mut self) -> String {
        self.fresh += 1;
        format!("x{}", self.fresh)
    }

    // A type with at most depth levels of `->` and `Pair`.
    fn ty(&mut self, depth: u32) -> Type {
        if self.rng.chance(10) {
            return Type::W32;
        }
        match self.rng.below(if depth == 0 { 2 } else { 5 }) {
            0 | 2 => Type::Nat,
            1 => Type::Bool,
            3 => pair(self.ty(depth - 1), self.ty(depth - 1)),
            _ => fun(self.ty(depth - 1), self.ty(depth - 1)),
        }
    }

    // A type with no `->`, so that a result of this type can be read back and compared.
    fn data_type(&mut self, depth: u32) -> Type {
        if self.rng.chance(10) {
            return Type::W32;
        }
        match self.rng.below(if depth == 0 { 2 } else { 3 }) {
            0 => Type::Nat,
            1 => Type::Bool,
            _ => pair(self.data_type(depth - 1), self.data_type(depth - 1)),
        }
    }

    // Every variable or definition in scope that gives a value of type ty when applied to some
    // number of arguments, with the types of those arguments. A local shadows nothing, because every
    // name is fresh.
    fn heads(&self, ty: &Type) -> Vec<(String, Vec<Type>)> {
        // `_` can't be used as a value, and a variable holding a function is used at most once.
        let locals = self.locals.iter().filter(|l| l.name != "_" && !(l.used && has_fun(&l.ty)));
        let in_scope = locals.map(|l| (&l.name, &l.ty)).chain(self.globals.iter().map(|g| (&g.name, &g.ty)));
        in_scope.flat_map(|(name, t)| ways(t, ty).into_iter().map(|args| (name.clone(), args))).collect()
    }

    // Records that the variable x has been used, if it is a local.
    fn mark_used(&mut self, x: &str) {
        if let Some(l) = self.locals.iter_mut().rev().find(|l| l.name == x) {
            l.used = true;
        }
    }

    // An expression of type ty, with depth levels of forms at most, above the leaves.
    fn expr(&mut self, ty: &Type, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(20) {
            return self.leaf(ty);
        }
        let d = depth - 1;
        // Where a recursive definition can call itself, it often does.
        if !self.smaller.is_empty()
            && self.rng.chance(40)
            && let Some(e) = self.self_call(ty, d)
        {
            return e;
        }
        loop {
            let e = match self.rng.below(7) {
                0 => self.let_form(ty, d),
                1 => self.let_pair(ty, d),
                2 => {
                    let c = self.expr(&Type::Bool, d);
                    expr(ExprKind::If(Box::new(c), Box::new(self.expr(ty, d)), Box::new(self.expr(ty, d))))
                }
                3 => self.match_form(ty, d),
                4 => match self.call(ty, d) {
                    Some(e) => e,
                    None => continue,
                },
                5 => {
                    // A λ applied on the spot.
                    let t = self.ty(1);
                    let arg = self.expr(&t, d);
                    let f = self.lambda(t, ty, d);
                    app(f, arg)
                }
                _ => self.typed_form(ty, d),
            };
            return e;
        }
    }

    // A variable or a definition of type ty, or else a literal, or the smallest form of type ty.
    fn leaf(&mut self, ty: &Type) -> Expr {
        let vars: Vec<String> = self.heads(ty).into_iter().filter(|(_, args)| args.is_empty()).map(|(x, _)| x).collect();
        if !vars.is_empty() && self.rng.chance(60) {
            let x = vars[self.rng.below(vars.len())].clone();
            self.mark_used(&x);
            return expr(ExprKind::var(x));
        }
        match ty {
            // Mostly small numbers, so that matches take their literal arms, and sometimes a large
            // one. Not u32::MAX: `+` is checked, and the net also runs the bodies of λs that are
            // never applied, which the evaluator skips, so the two would disagree on overflow.
            // 2^20 overflows only in a sum of over 4,000 of them.
            Type::Nat => expr(ExprKind::Nat(if self.rng.chance(5) { 1 << 20 } else { self.rng.below(6) as u32 })),
            Type::Bool => expr(ExprKind::Bool(self.rng.chance(50))),
            // Small ones, and the bit patterns at the edges of the signed and unsigned readings.
            Type::W32 => {
                let edges = [0, 1, 5, u32::MAX, 1 << 31, (1 << 31) - 1];
                expr(ExprKind::W32(edges[self.rng.below(edges.len())]))
            }
            // Not drawn by `ty` yet: a random index is not known to be in range.
            Type::Array => expr(ExprKind::Array(ArrayForm::New, vec![expr(ExprKind::Nat(0)), expr(ExprKind::Nat(0))])),
            Type::String => expr(ExprKind::Str("a".into())),
            Type::Stream => expr(ExprKind::End),
            Type::Lines => expr(ExprKind::End),
            Type::Pair(a, b) => expr(ExprKind::Pair(Box::new(self.leaf(a)), Box::new(self.leaf(b)))),
            Type::Fun(a, b) => self.lambda((**a).clone(), b, 0),
            Type::Vec(..) | Type::Adt(..) | Type::Var(_) | Type::Meta(_) => unreachable!("random programs have no vectors, ADTs or type parameters yet"),
        }
    }

    // (fn (x a) e), where e has type b.
    fn lambda(&mut self, a: Type, b: &Type, depth: u32) -> Expr {
        let x = self.name();
        self.locals.push(Local { name: x.clone(), ty: a.clone(), at_least: 0, used: false });
        let body = self.expr(b, depth);
        self.locals.pop();
        expr(ExprKind::Fn(None, x, Some(a), Box::new(body)))
    }

    // (let (x e) e). Sometimes x is `_`, which binds a value that is never used.
    fn let_form(&mut self, ty: &Type, d: u32) -> Expr {
        let t = self.ty(1);
        let value = self.expr(&t, d);
        let x = if self.rng.chance(10) { "_".to_string() } else { self.name() };
        self.locals.push(Local { name: x.clone(), ty: t, at_least: 0, used: false });
        let body = self.expr(ty, d);
        self.locals.pop();
        expr(ExprKind::Let(None, Pattern::Name(x), Box::new(value), Box::new(body)))
    }

    // (let ((x y) e) e)
    fn let_pair(&mut self, ty: &Type, d: u32) -> Expr {
        let (a, b) = (self.ty(1), self.ty(1));
        let value = self.expr(&pair(a.clone(), b.clone()), d);
        let (x, y) = (self.name(), self.name());
        self.locals.push(Local { name: x.clone(), ty: a, at_least: 0, used: false });
        self.locals.push(Local { name: y.clone(), ty: b, at_least: 0, used: false });
        let body = self.expr(ty, d);
        self.locals.truncate(self.locals.len() - 2);
        expr(ExprKind::Let(None, Pattern::Pair(x, y), Box::new(value), Box::new(body)))
    }

    // (match e (0 e) … (n e)), with zero to three literal arms. The default's binder n is at least
    // the number of literal arms, which is what makes `(- n k)` safe. In a recursive definition, half
    // the matches are on the measure, and their defaults can call the definition again.
    fn match_form(&mut self, ty: &Type, d: u32) -> Expr {
        let on_measure = !self.measures.is_empty() && self.rng.chance(50);
        self.match_on(ty, d, on_measure, 0)
    }

    // A match, on the measure if on_measure, with at least min_arms literal arms.
    fn match_on(&mut self, ty: &Type, d: u32, on_measure: bool, min_arms: usize) -> Expr {
        let scrutinee = if on_measure {
            expr(ExprKind::var(self.measures[self.rng.below(self.measures.len())].clone()))
        } else {
            self.expr(&Type::Nat, d)
        };
        let arms: Vec<Expr> = (0..min_arms + self.rng.below(4 - min_arms)).map(|_| self.expr(ty, d)).collect();
        let k = arms.len() as u32;
        let n = self.name();
        self.locals.push(Local { name: n.clone(), ty: Type::Nat, at_least: k, used: false });
        if on_measure {
            self.measures.push(n.clone());
            if k > 0 {
                self.smaller.push((n.clone(), k));
            }
        }
        let default = self.expr(ty, d);
        if on_measure {
            self.measures.pop();
            if k > 0 {
                self.smaller.pop();
            }
        }
        self.locals.pop();
        expr(ExprKind::Match(Box::new(scrutinee), arms, n, Box::new(default)))
    }

    // (f (- m j) …), a call of the recursive definition f being generated, on a smaller measure.
    // None when f can't call itself here, or can't give type ty.
    fn self_call(&mut self, ty: &Type, d: u32) -> Option<Expr> {
        let f = self.current.clone()?;
        if self.smaller.is_empty() || self.self_calls == MAX_SELF_CALLS {
            return None;
        }
        // The measure comes first, so a call needs at least one argument.
        let ways: Vec<_> = ways(&f.ty, ty).into_iter().filter(|args| !args.is_empty()).collect();
        if ways.is_empty() {
            return None;
        }
        self.self_calls += 1;
        let args = &ways[self.rng.below(ways.len())];
        let (m, k) = self.smaller[self.rng.below(self.smaller.len())].clone();
        let j = 1 + self.rng.below(k as usize) as u32;
        let measure = expr(ExprKind::Op(Op::Sub, Box::new(expr(ExprKind::var(m))), Box::new(expr(ExprKind::Nat(j)))));
        let first = app(expr(ExprKind::var(f.name)), measure);
        Some(args[1..].iter().fold(first, |f, t| {
            let a = self.expr(t, d);
            app(f, a)
        }))
    }

    // A variable or definition in scope, applied to as many arguments as it takes to give type ty.
    // None when nothing in scope can give ty.
    fn call(&mut self, ty: &Type, d: u32) -> Option<Expr> {
        let heads: Vec<_> = self.heads(ty).into_iter().filter(|(_, args)| !args.is_empty()).collect();
        if heads.is_empty() {
            return None;
        }
        let (f, args) = heads[self.rng.below(heads.len())].clone();
        self.mark_used(&f);
        let recursive = self.globals.iter().any(|g| g.name == f && g.recursive);
        Some(args.iter().enumerate().fold(expr(ExprKind::var(f)), |f, (i, t)| {
            // A small measure, so that the recursion stays short.
            let a = if recursive && i == 0 { expr(ExprKind::Nat(self.rng.below(9) as u32)) } else { self.expr(t, d) };
            app(f, a)
        }))
    }

    // A form that only one type has: an operation, a pair or a λ.
    fn typed_form(&mut self, ty: &Type, d: u32) -> Expr {
        let op = |op, a, b| expr(ExprKind::Op(op, Box::new(a), Box::new(b)));
        match ty {
            Type::Nat if self.rng.chance(10) => {
                let bits = [Op::BitAnd, Op::BitOr, Op::BitXor, Op::Shl, Op::Shr];
                op(bits[self.rng.below(bits.len())], self.expr(ty, d), self.expr(ty, d))
            }
            // A divisor of at least 1, so no program divides by zero.
            Type::Nat if self.rng.chance(8) => {
                let div = if self.rng.chance(50) { Op::Div } else { Op::Mod };
                let divisor = op(Op::Max, self.expr(ty, d), expr(ExprKind::Nat(1)));
                op(div, self.expr(ty, d), divisor)
            }
            // `natu` can give up to 2^32 - 1, so it is taken mod 64 before anything adds to it.
            Type::Nat if self.rng.chance(5) => {
                let natu = op(Op::NatU, self.expr(&Type::W32, d), expr(ExprKind::Nat(0)));
                op(Op::Mod, natu, expr(ExprKind::Nat(64)))
            }
            Type::Nat if self.rng.chance(15) => op(Op::Min, self.expr(ty, d), self.expr(ty, d)),
            Type::Nat if self.rng.chance(15) => op(Op::Max, self.expr(ty, d), self.expr(ty, d)),
            Type::Nat if self.rng.chance(60) => op(Op::Add, self.expr(ty, d), self.expr(ty, d)),
            Type::Nat => {
                let bounded: Vec<(String, u32)> = (self.locals.iter())
                    .filter(|l| l.ty == Type::Nat && l.at_least > 0)
                    .map(|l| (l.name.clone(), l.at_least))
                    .collect();
                if bounded.is_empty() {
                    op(Op::Sub, self.expr(ty, d), expr(ExprKind::Nat(0)))
                } else {
                    let (n, at_least) = bounded[self.rng.below(bounded.len())].clone();
                    let k = 1 + self.rng.below(at_least as usize) as u32;
                    op(Op::Sub, expr(ExprKind::var(n)), expr(ExprKind::Nat(k)))
                }
            }
            Type::Bool if self.rng.chance(20) => {
                let logic = if self.rng.chance(50) { Op::And } else { Op::Or };
                op(logic, self.expr(&Type::Bool, d), self.expr(&Type::Bool, d))
            }
            Type::Bool if self.rng.chance(10) => {
                let lt = [Op::Word(WordOp::Lt, Mode::U), Op::Word(WordOp::Lt, Mode::S), Op::Eq];
                op(lt[self.rng.below(lt.len())], self.expr(&Type::W32, d), self.expr(&Type::W32, d))
            }
            Type::Bool if self.rng.chance(50) => op(Op::Lt, self.expr(&Type::Nat, d), self.expr(&Type::Nat, d)),
            Type::Bool => {
                let t = if self.rng.chance(50) { Type::Nat } else { Type::Bool };
                op(Op::Eq, self.expr(&t, d), self.expr(&t, d))
            }
            // Only ops that can't fail on the edge values: the wrapping ones, the sign-free ones,
            // min, max and shifts, and an unsigned divide by at least 1. Checked `+u` and `+s`
            // overflow too easily on -1w and 2^31, and the net runs λ bodies the evaluator skips.
            Type::W32 if self.rng.chance(60) => {
                let ops = [
                    Op::Word(WordOp::Add, Mode::Wrap),
                    Op::Word(WordOp::Sub, Mode::Wrap),
                    Op::Word(WordOp::Mul, Mode::Wrap),
                    Op::Word(WordOp::Min, Mode::U),
                    Op::Word(WordOp::Min, Mode::S),
                    Op::Word(WordOp::Max, Mode::U),
                    Op::Word(WordOp::Max, Mode::S),
                    Op::Word(WordOp::Shr, Mode::U),
                    Op::Word(WordOp::Shr, Mode::S),
                    Op::BitAnd,
                    Op::BitOr,
                    Op::BitXor,
                    Op::Shl,
                ];
                op(ops[self.rng.below(ops.len())], self.expr(ty, d), self.expr(ty, d))
            }
            Type::W32 if self.rng.chance(20) => {
                let div = if self.rng.chance(50) { WordOp::Div } else { WordOp::Mod };
                let divisor = op(Op::Word(WordOp::Max, Mode::U), self.expr(ty, d), expr(ExprKind::W32(1)));
                op(Op::Word(div, Mode::U), self.expr(ty, d), divisor)
            }
            Type::W32 => op(Op::ToW32, self.expr(&Type::Nat, d), expr(ExprKind::W32(0))),
            Type::Pair(a, b) => expr(ExprKind::Pair(Box::new(self.expr(a, d)), Box::new(self.expr(b, d)))),
            Type::Array => expr(ExprKind::Array(
                ArrayForm::Push,
                vec![self.expr(&Type::Array, d), self.expr(&Type::Nat, d)],
            )),
            Type::String => expr(ExprKind::Cat(
                Box::new(expr(ExprKind::Str(String::new()))),
                Box::new(self.expr(&Type::String, d)),
            )),
            Type::Stream => expr(ExprKind::Link(Box::new(self.expr(&Type::Nat, d)), Box::new(self.expr(&Type::Stream, d)))),
            Type::Lines => expr(ExprKind::PrintLn(Box::new(expr(ExprKind::Str(String::new()))), Box::new(self.expr(&Type::Lines, d)))),
            Type::Fun(a, b) => self.lambda((**a).clone(), b, d),
            Type::Vec(..) | Type::Adt(..) | Type::Var(_) | Type::Meta(_) => unreachable!("random programs have no vectors, ADTs or type parameters yet"),
        }
    }

    // An expression with the value of e, of data type ty, that makes the net expand every `REF`
    // in the result. A `REF` expands only when it meets a principal port, so `(def (main) Nat k)`
    // ends as `@k`, not as k's value: an open question in `runtime-notes.md` §9. Until it is settled,
    // each part of main's result goes through an `OPE`, a `SWI` or a pair destructor.
    fn force(&mut self, e: Expr, ty: &Type) -> Expr {
        let boxed = Box::new;
        match ty {
            Type::Nat => expr(ExprKind::Op(Op::Add, boxed(e), boxed(expr(ExprKind::Nat(0))))),
            // Two conversions, so the value passes through an `OPE`.
            Type::W32 => {
                let nat = expr(ExprKind::Op(Op::NatU, boxed(e), boxed(expr(ExprKind::Nat(0)))));
                expr(ExprKind::Op(Op::ToW32, boxed(nat), boxed(expr(ExprKind::W32(0)))))
            }
            Type::Bool => {
                expr(ExprKind::If(boxed(e), boxed(expr(ExprKind::Bool(true))), boxed(expr(ExprKind::Bool(false)))))
            }
            Type::Pair(a, b) => {
                let (x, y) = (self.name(), self.name());
                let parts = ExprKind::Pair(
                    boxed(self.force(expr(ExprKind::var(x.clone())), a)),
                    boxed(self.force(expr(ExprKind::var(y.clone())), b)),
                );
                expr(ExprKind::Let(None, Pattern::Pair(x, y), boxed(e), boxed(expr(parts))))
            }
            Type::Array | Type::Fun(..) | Type::Vec(..) | Type::Adt(..) | Type::Var(_) | Type::Meta(_) => unreachable!("main's result is not this type"),
            Type::String => expr(ExprKind::Cat(Box::new(expr(ExprKind::Str(String::new()))), Box::new(e))),
            Type::Stream => expr(ExprKind::Link(Box::new(expr(ExprKind::Nat(0))), Box::new(e))),
            Type::Lines => expr(ExprKind::PrintLn(Box::new(expr(ExprKind::Str(String::new()))), Box::new(e))),
        }
    }

    // (def (f (x A) …) R e), with up to two parameters, plus the measure when f is recursive.
    fn def(&mut self, name: String) -> Def {
        let recursive = self.rng.chance(50);
        let mut params: Vec<(String, Type)> = (0..self.rng.below(3)).map(|_| (self.name(), self.ty(1))).collect();
        if recursive {
            params.insert(0, (self.name(), Type::Nat));
        }
        let result = self.ty(1);
        let ty = params.iter().rev().fold(result.clone(), |r, (_, t)| fun(t.clone(), r));
        let global = Global { name: name.clone(), ty, recursive };
        if recursive {
            self.current = Some(global.clone());
            self.measures = vec![params[0].0.clone()];
            self.self_calls = 0;
        }
        self.locals = params.iter().map(|(x, t)| Local { name: x.clone(), ty: t.clone(), at_least: 0, used: false }).collect();
        // Most recursive definitions match on the measure first, as fib does.
        let body = if recursive && self.rng.chance(80) {
            self.match_on(&result, 3, true, 1)
        } else {
            self.expr(&result, 3)
        };
        self.locals.clear();
        self.current = None;
        self.measures.clear();
        self.globals.push(global);
        Def { name, implicits: Vec::new(), type_params: Vec::new(), params, param_quantities: Vec::new(), shared: Vec::new(), result, body, marks: Vec::new(), pos: 0 }
    }
}

// The program for seed: up to three definitions, then `main`, whose result is data.
fn program(seed: u64) -> String {
    let mut g = Gen {
        rng: Rng(seed),
        fresh: 0,
        globals: Vec::new(),
        locals: Vec::new(),
        current: None,
        measures: Vec::new(),
        smaller: Vec::new(),
        self_calls: 0,
    };
    let mut defs: Vec<Def> = (0..g.rng.below(4)).map(|i| g.def(format!("f{i}"))).collect();
    let result = g.data_type(1);
    let body = g.expr(&result, 4);
    let body = g.force(body, &result);
    defs.push(Def { name: "main".to_string(), implicits: Vec::new(), type_params: Vec::new(), params: Vec::new(), param_quantities: Vec::new(), shared: Vec::new(), result, body, marks: Vec::new(), pos: 0 });
    defs.iter().map(|d| format!("{d}\n")).collect()
}

// How much work a program may take in the evaluator before it is skipped. The net does roughly as
// much work, plus the bodies of λs that are never applied, and the end-to-end helpers stop it at 50
// million interactions.
const LIMITS: Limits = Limits { calls: 20_000, depth: 200 };

// Checks the program for seed, and returns false if it was skipped for going past LIMITS.
fn check_seed(seed: u64) -> bool {
    let src = program(seed);
    let module = ast::parse(&src).unwrap_or_else(|e| panic!("seed {seed}: {e} in\n{src}"));
    if eval::run_limited(&src, &module, LIMITS).is_none() {
        return false;
    }
    // The runtimes' interaction counts aren't compared here (see multithread agreement tests).
    // Their results are.
    if std::panic::catch_unwind(|| common::run_with(&src, false)).is_err() {
        panic!("seed {seed} fails on\n{src}");
    }
    true
}

#[test]
fn random_programs() {
    let seeds = 0..500;
    let skipped = seeds.clone().filter(|&seed| !check_seed(seed)).count();
    // Skipping too many would make the test weaker than it looks.
    assert!(skipped < seeds.count() / 10, "{skipped} programs went past the limits");
}

// Change the seed to run one program again.
#[test]
fn one_seed() {
    assert!(check_seed(0), "skipped: past the limits");
}
