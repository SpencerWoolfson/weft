//! The reference evaluator: runs a program on its definitions, without compiling it
//! (runtime-notes §11, item 1).
//!
//! The evaluator is the meaning of a program that the compiler must preserve. Tests compile a
//! program, run the net on both runtimes, and compare the result with what `run` gives here.
//!
//! **Evaluation is call by value,** except that only the chosen arm of an `if` or a `match` runs.
//! The net differs in one way: it also reduces the body of a λ that is never applied (runtime-notes
//! §8, "The first compiler"). The two agree on every program that terminates and never subtracts
//! past 0 under such a λ.
//!
//! The program must have passed the type checker. Ill-typed programs panic here.
//!
//! A program can run forever, and each call nests Rust stack frames, so `run_limited` gives up
//! after a number of calls, or when calls nest too deeply. Calls count both calls of definitions and
//! applications of λs. `run` has no limits; deep recursion overflows the stack there.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::rc::Rc;

use crate::ast::{AdtArm, ArrayForm, Def, Expr, ExprKind, Module, Mode, Op, Pattern, WordOp};
use crate::sexp::{Error, line_col};

// A value borrows from the definitions it came from, because a closure holds its λ's body. The
// lifetime 'a is how long those definitions live.
#[derive(Clone, Debug)]
pub enum Value<'a> {
    Nat(u32),
    W32(u32), // the bits; printed signed, as readback prints the runtime's I32 kind
    Bool(bool),
    Pair(Box<Value<'a>>, Box<Value<'a>>),
    // A flat array of Nats. `Rc` so a second use shares the elements; writes clone the `Vec`.
    Array(Rc<Vec<u32>>),
    // UTF-8 text. `Rc` so a second use shares the bytes; a write clones.
    Str(Rc<str>),
    // A finite stream of Nats, head first. `(end)` is empty. The net is a CON chain ended by `*`.
    Stream(Vec<u32>),
    // A finite stream of lines. Each line is the text, without the trailing newline.
    Lines(Vec<Rc<str>>),
    // A λ and the variables it captured. `Rc` makes copying a closure cheap: copies share one
    // captured environment instead of each cloning it.
    Closure(Rc<Closure<'a>>),
    // A definition, by index, applied to fewer arguments than it has parameters.
    Partial(usize, Vec<Value<'a>>),
}

#[derive(Debug)]
pub struct Closure<'a> {
    param: &'a str,
    body: &'a Expr,
    env: Env<'a>,
}

// The local variables in scope, innermost last, as in the type checker.
type Env<'a> = Vec<(&'a str, Value<'a>)>;

impl Value<'_> {
    // Whether the value is data: a Nat, a Bool, or pairs of them. Only data can be compared with
    // what the runtime reads back, because a function in the net is a net, not a closure.
    pub fn is_data(&self) -> bool {
        match self {
            Value::Nat(_) | Value::W32(_) | Value::Bool(_) => true,
            Value::Pair(a, b) => a.is_data() && b.is_data(),
            // Printed like readback: `(#1u (#2u *))`, or `*` when empty.
            Value::Stream(_) | Value::Lines(_) => true,
            // Readback prints a handle as `#hN`, not its elements, so an array is not data yet.
            // Printed with the same quotes as readback.
            Value::Str(_) => true,
            Value::Array(_) | Value::Closure(_) | Value::Partial(..) => false,
        }
    }
}

// Data prints the way the runtime reads it back: `#3u`, `#true`, `(#1u #false)`. A Nat is the
// runtime's U32, hence the `u`.
impl fmt::Display for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Nat(n) => write!(f, "#{n}u"),
            Value::W32(bits) => write!(f, "#{}", *bits as i32),
            Value::Bool(b) => write!(f, "#{b}"),
            Value::Pair(a, b) => write!(f, "({a} {b})"),
            Value::Stream(xs) => {
                let mut text = "*".to_string();
                for n in xs.iter().rev() {
                    text = format!("(#{n}u {text})");
                }
                f.write_str(&text)
            }
            Value::Lines(xs) => {
                let mut text = "*".to_string();
                for line in xs.iter().rev() {
                    text = format!("({} {text})", crate::sexp::quote(line));
                }
                f.write_str(&text)
            }
            Value::Str(s) => write!(f, "{}", crate::sexp::quote(s)),
            Value::Array(xs) => {
                write!(f, "[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "#{x}u")?;
                }
                write!(f, "]")
            }
            Value::Closure(_) | Value::Partial(..) => f.write_str("<function>"),
        }
    }
}

// Runs `main`. src is the text the definitions were parsed from, for error messages.
pub fn run<'a>(src: &str, module: &'a Module) -> Result<Value<'a>, Error> {
    let unlimited = Limits { calls: u64::MAX, depth: u32::MAX };
    run_limited(src, module, unlimited).expect("u64::MAX calls take longer than any test")
}

// How much work `run_limited` may do.
#[derive(Clone, Copy)]
pub struct Limits {
    pub calls: u64, // calls in all
    pub depth: u32, // calls running at once, each inside the one before
}

// Runs `main`, but returns None if it goes past the limits.
pub fn run_limited<'a>(src: &str, module: &'a Module, limits: Limits) -> Option<Result<Value<'a>, Error>> {
    run_with(src, module, limits).0
}

// Constructors built and matched while running `main`, by field count (plans/done/constructor-labels.md,
// step 1). `built[k]` counts constructor values made with k fields (the evaluator has no partially
// applied constructors); `matched[k]` counts `match` arms taken on a constructor with k fields.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CtorCounts {
    pub built: BTreeMap<usize, u64>,
    pub matched: BTreeMap<usize, u64>,
}

// Runs `main` and also returns how many constructors it built and matched.
pub fn run_counting<'a>(src: &str, module: &'a Module) -> (Result<Value<'a>, Error>, CtorCounts) {
    let unlimited = Limits { calls: u64::MAX, depth: u32::MAX };
    let (result, counts) = run_with(src, module, unlimited);
    (result.expect("u64::MAX calls take longer than any test"), counts)
}

fn run_with<'a>(src: &str, module: &'a Module, limits: Limits) -> (Option<Result<Value<'a>, Error>>, CtorCounts) {
    let globals = module.defs.iter().enumerate().map(|(i, d)| (d.name.as_str(), i)).collect();
    let evaluator = Evaluator {
        src,
        module,
        globals,
        calls_left: Cell::new(limits.calls),
        depth_left: Cell::new(limits.depth),
        ctors: RefCell::new(CtorCounts::default()),
    };
    let Some(&main) = evaluator.globals.get("main") else {
        return (Some(Err(Error("no `main` definition".to_string()))), CtorCounts::default());
    };
    let result = match evaluator.call(main, Vec::new()) {
        Ok(v) => Some(Ok(v)),
        Err(Stop::Error(e)) => Some(Err(e)),
        Err(Stop::GaveUp) => None,
    };
    (result, evaluator.ctors.into_inner())
}

// Why evaluation stopped before giving a value.
enum Stop {
    Error(Error),
    GaveUp, // it went past its limits
}

type Eval<'a> = Result<Value<'a>, Stop>;

struct Evaluator<'s, 'a> {
    src: &'s str,
    module: &'a Module,
    globals: HashMap<&'a str, usize>, // index into defs
    // A `Cell` lets the counts change through the `&self` that every method takes. Changing them
    // any other way would need `&mut self` in every method, only for these two numbers.
    calls_left: Cell<u64>,
    depth_left: Cell<u32>,
    // Constructor counts, behind a `RefCell` for the same reason: `&self` methods update a map.
    ctors: RefCell<CtorCounts>,
}

impl<'a> Evaluator<'_, 'a> {
    fn defs(&self) -> &'a [Def] {
        &self.module.defs
    }

    fn error<T>(&self, pos: usize, msg: impl fmt::Display) -> Result<T, Stop> {
        let (line, col) = line_col(self.src, pos);
        Err(Stop::Error(Error(format!("{line}:{col}: {msg}"))))
    }

    // Evaluates e in env as one call, counted against the limits.
    fn in_call(&self, env: &mut Env<'a>, e: &'a Expr) -> Eval<'a> {
        let (calls, depth) = (self.calls_left.get(), self.depth_left.get());
        if calls == 0 || depth == 0 {
            return Err(Stop::GaveUp);
        }
        self.calls_left.set(calls - 1);
        self.depth_left.set(depth - 1);
        let result = self.eval(env, e);
        self.depth_left.set(depth);
        result
    }

    // Runs definition i on all its arguments.
    fn call(&self, i: usize, args: Vec<Value<'a>>) -> Eval<'a> {
        let def = &self.defs()[i];
        let mut env: Env = def.params.iter().map(|(x, _)| x.as_str()).zip(args).collect();
        self.in_call(&mut env, &def.body)
    }

    fn apply(&self, f: Value<'a>, arg: Value<'a>) -> Eval<'a> {
        match f {
            Value::Closure(c) => {
                let mut env = c.env.clone();
                env.push((c.param, arg));
                self.in_call(&mut env, c.body)
            }
            Value::Partial(i, mut args) => {
                args.push(arg);
                if args.len() == self.defs()[i].params.len() {
                    self.call(i, args)
                } else {
                    Ok(Value::Partial(i, args))
                }
            }
            _ => unreachable!("the checker allows only functions to be applied"),
        }
    }

    fn construct(&self, tag: u32, fields: Vec<Value<'a>>) -> Value<'a> {
        *self.ctors.borrow_mut().built.entry(fields.len()).or_default() += 1;
        let payload = match fields.len() {
            // A constructor without fields is its tag alone, as in the net (proposals/done/constructor-labels.md).
            0 => return Value::Nat(tag),
            1 => fields.into_iter().next().unwrap(),
            _ => {
                let mut fields = fields.into_iter().rev();
                let last = fields.next().unwrap();
                fields.fold(last, |rest, a| Value::Pair(Box::new(a), Box::new(rest)))
            }
        };
        Value::Pair(Box::new(Value::Nat(tag)), Box::new(payload))
    }

    fn match_adt(&self, env: &mut Env<'a>, scrutinee: &'a Expr, arms: &'a [AdtArm]) -> Eval<'a> {
        // A constructor with fields is (tag payload); one without is its tag alone.
        let (k, payload) = match self.eval(env, scrutinee)? {
            Value::Pair(tag, payload) => {
                let Value::Nat(k) = *tag else {
                    unreachable!("ADT tags are Nats")
                };
                (k, *payload)
            }
            Value::Nat(k) => (k, Value::Stream(Vec::new())),
            _ => unreachable!("the checker allows ADT match only on a data value"),
        };
        let arm = arms
            .iter()
            .find(|a| self.module.ctor(&a.ctor).map(|(_, tag)| tag as u32) == Some(k))
            .expect("exhaustive match");
        *self.ctors.borrow_mut().matched.entry(arm.binders.len()).or_default() += 1;
        let fields = unnest_payload(payload, arm.binders.len());
        let depth = env.len();
        for (b, v) in arm.binders.iter().zip(fields) {
            env.push((b.as_str(), v));
        }
        let result = self.eval(env, &arm.body);
        env.truncate(depth);
        result
    }
}

fn unnest_payload(payload: Value<'_>, n: usize) -> Vec<Value<'_>> {
    match n {
        0 => Vec::new(),
        1 => vec![payload],
        _ => {
            let mut out = Vec::new();
            let mut rest = payload;
            for i in 0..n {
                if i + 1 == n {
                    out.push(rest);
                    break;
                }
                let Value::Pair(a, b) = rest else {
                    unreachable!("constructor fields are nested pairs")
                };
                out.push(*a);
                rest = *b;
            }
            out
        }
    }
}

impl<'a> Evaluator<'_, 'a> {

    // The value of e, with x bound to v.
    fn eval_with(&self, env: &mut Env<'a>, x: &'a str, v: Value<'a>, e: &'a Expr) -> Eval<'a> {
        env.push((x, v));
        let result = self.eval(env, e);
        env.pop();
        result
    }

    fn eval_nat_vec(&self, env: &mut Env<'a>, v: &'a Expr) -> Result<Vec<u32>, Stop> {
        let mut v = self.eval(env, v)?;
        let mut nats = Vec::new();
        while let Value::Pair(a, rest) = v {
            let Value::Nat(a) = *a else {
                unreachable!("the checker allows this only on Nats")
            };
            nats.push(a);
            v = *rest;
        }
        let Value::Nat(last) = v else {
            unreachable!("the checker allows this only on Nats")
        };
        nats.push(last);
        Ok(nats)
    }

    fn nats_to_vec(&self, mut nats: Vec<u32>) -> Value<'a> {
        let last = Value::Nat(nats.pop().unwrap());
        nats.into_iter()
            .rev()
            .fold(last, |rest, a| Value::Pair(Box::new(Value::Nat(a)), Box::new(rest)))
    }

    fn eval(&self, env: &mut Env<'a>, e: &'a Expr) -> Eval<'a> {
        lang::deep(|| self.eval_node(env, e))
    }

    fn eval_app(&self, env: &mut Env<'a>, e: &'a Expr) -> Eval<'a> {
        let mut args = Vec::new();
        let mut head = e;
        while let ExprKind::App(f, a) = &head.kind {
            args.push(a.as_ref());
            head = f;
        }
        args.reverse();
        if let ExprKind::Var(name, _) = &head.kind
            && env.iter().rev().all(|(y, _)| y != name)
            && let Some((data, tag)) = self.module.ctor(name)
        {
            let ctor = &data.ctors[tag];
            if args.len() == ctor.fields.len() {
                let mut fields = Vec::new();
                for a in args {
                    fields.push(self.eval(env, a)?);
                }
                return Ok(self.construct(tag as u32, fields));
            }
        }
        let mut f = self.eval(env, head)?;
        for a in args {
            let a = self.eval(env, a)?;
            f = self.apply(f, a)?;
        }
        Ok(f)
    }

    fn eval_node(&self, env: &mut Env<'a>, e: &'a Expr) -> Eval<'a> {
        Ok(match &e.kind {
            // A local shadows a definition of the same name.
            ExprKind::Var(x, _) => match env.iter().rev().find(|(y, _)| y == x) {
                Some((_, v)) => v.clone(),
                None => {
                    if let Some((data, tag)) = self.module.ctor(x) {
                        let ctor = &data.ctors[tag];
                        if ctor.fields.is_empty() {
                            self.construct(tag as u32, Vec::new())
                        } else {
                            unreachable!("partial constructor values are not supported in the evaluator yet")
                        }
                    } else {
                        let i = self.globals[x.as_str()];
                        if self.defs()[i].params.is_empty() {
                            self.call(i, Vec::new())?
                        } else {
                            Value::Partial(i, Vec::new())
                        }
                    }
                }
            },
            ExprKind::Nat(n) => Value::Nat(*n),
            ExprKind::W32(bits) => Value::W32(*bits),
            ExprKind::Bool(b) => Value::Bool(*b),
            ExprKind::Str(s) => Value::Str(Rc::from(s.as_str())),
            ExprKind::Cat(a, b) => {
                let Value::Str(a) = self.eval(env, a)? else { unreachable!("the checker allows `cat` only on a String") };
                let Value::Str(b) = self.eval(env, b)? else { unreachable!("the checker allows `cat` only on a String") };
                Value::Str(Rc::from(format!("{a}{b}").as_str()))
            }
            ExprKind::App(..) => self.eval_app(env, e)?,
            ExprKind::Fn(_, x, _, body) => Value::Closure(Rc::new(Closure { param: x, body, env: env.clone() })),
            ExprKind::Let(_, Pattern::Name(x), value, body) => {
                let v = self.eval(env, value)?;
                self.eval_with(env, x, v, body)?
            }
            ExprKind::Let(_, Pattern::Pair(x, y), value, body) => {
                match self.eval(env, value)? {
                    Value::Pair(a, b) => {
                        env.push((x, *a));
                        let result = self.eval_with(env, y, *b, body);
                        env.pop();
                        result?
                    }
                    Value::Stream(xs) => {
                        let Some((h, tail)) = xs.split_first() else {
                            return self.error(e.pos, "let on an empty stream");
                        };
                        env.push((x, Value::Nat(*h)));
                        let result = self.eval_with(env, y, Value::Stream(tail.to_vec()), body);
                        env.pop();
                        result?
                    }
                    Value::Lines(xs) => {
                        let Some((h, tail)) = xs.split_first() else {
                            return self.error(e.pos, "let on empty lines");
                        };
                        env.push((x, Value::Str(Rc::clone(h))));
                        let result = self.eval_with(env, y, Value::Lines(tail.to_vec()), body);
                        env.pop();
                        result?
                    }
                    _ => unreachable!("the checker allows only pairs, streams, and lines to be taken apart"),
                }
            }
            ExprKind::Pair(a, b) => Value::Pair(Box::new(self.eval(env, a)?), Box::new(self.eval(env, b)?)),
            // Nested pairs, as the net stores a vector.
            ExprKind::Vec(items) => {
                let mut values = items.iter().rev().map(|a| self.eval(env, a));
                let last = values.next().expect("a vector has at least one value")?;
                values.try_fold(last, |rest, a| Ok(Value::Pair(Box::new(a?), Box::new(rest))))?
            }
            ExprKind::MatchLength(..) => unreachable!("the evaluator runs specialized programs, with no match on a length"),
            // Sorted here with Rust's sort, not a network, so the network can be checked against it.
            ExprKind::SortVec(v, ..) => {
                let mut nats = self.eval_nat_vec(env, v)?;
                nats.sort();
                self.nats_to_vec(nats)
            }
            ExprKind::TopVec(k, v, ..) => {
                let mut nats = self.eval_nat_vec(env, v)?;
                nats.sort();
                let k = *k as usize;
                let top: Vec<_> = nats.into_iter().rev().take(k).collect();
                let mut top = top;
                top.reverse(); // ascending, matching the selection network
                if k == 1 {
                    Value::Nat(top.pop().unwrap())
                } else {
                    self.nats_to_vec(top)
                }
            }
            ExprKind::End => Value::Stream(Vec::new()),
            ExprKind::Link(n, s) | ExprKind::Print(n, s) => {
                let Value::Nat(n) = self.eval(env, n)? else { unreachable!("the checker allows this only on a Nat") };
                let Value::Stream(mut xs) = self.eval(env, s)? else {
                    unreachable!("the checker allows this only onto a Stream")
                };
                xs.insert(0, n);
                Value::Stream(xs)
            }
            ExprKind::Read(s) => {
                let Value::Stream(xs) = self.eval(env, s)? else {
                    unreachable!("the checker allows `read` only on a Stream")
                };
                let Some((h, tail)) = xs.split_first() else {
                    return self.error(e.pos, "read on an empty stream");
                };
                Value::Pair(Box::new(Value::Nat(*h)), Box::new(Value::Stream(tail.to_vec())))
            }
            ExprKind::PrintLn(text, rest) => {
                let Value::Str(text) = self.eval(env, text)? else {
                    unreachable!("the checker allows `println` only on a String")
                };
                let mut lines = self.lines_at(env, rest)?;
                lines.insert(0, text);
                Value::Lines(lines)
            }
            ExprKind::ReadLn(s) => {
                let lines = self.lines_at(env, s)?;
                let Some((h, tail)) = lines.split_first() else {
                    return self.error(e.pos, "readln on empty lines");
                };
                Value::Pair(Box::new(Value::Str(Rc::clone(h))), Box::new(Value::Lines(tail.to_vec())))
            }
            ExprKind::Op(op, a, b) => match (op, self.eval(env, a)?, self.eval(env, b)?) {
                // Nat is the runtime's U32, and `+`, `-` and `*` are checked, as the net's `.CA`,
                // `.SB` and `.CM` are: a result outside 0..2^32 is an error, not a wrap.
                (Op::Add, Value::Nat(m), Value::Nat(n)) => match m.checked_add(n) {
                    Some(s) => Value::Nat(s),
                    None => return self.error(e.pos, format!("overflow: {m} + {n}")),
                },
                (Op::Sub, Value::Nat(m), Value::Nat(n)) => match m.checked_sub(n) {
                    Some(d) => Value::Nat(d),
                    None => return self.error(e.pos, format!("overflow: {m} - {n}")),
                },
                (Op::Mul, Value::Nat(m), Value::Nat(n)) => match m.checked_mul(n) {
                    Some(p) => Value::Nat(p),
                    None => return self.error(e.pos, format!("overflow: {m} * {n}")),
                },
                (Op::Div, Value::Nat(m), Value::Nat(n)) => match m.checked_div(n) {
                    Some(q) => Value::Nat(q),
                    None => return self.error(e.pos, format!("division by zero: {m} / {n}")),
                },
                (Op::Mod, Value::Nat(m), Value::Nat(n)) => match m.checked_rem(n) {
                    Some(r) => Value::Nat(r),
                    None => return self.error(e.pos, format!("division by zero: {m} % {n}")),
                },
                (Op::BitAnd, Value::Nat(m), Value::Nat(n)) => Value::Nat(m & n),
                (Op::BitOr, Value::Nat(m), Value::Nat(n)) => Value::Nat(m | n),
                (Op::BitXor, Value::Nat(m), Value::Nat(n)) => Value::Nat(m ^ n),
                // The count is taken mod 32, as the net's `wrapping_shl` / `wrapping_shr` do.
                (Op::Shl, Value::Nat(m), Value::Nat(n)) => Value::Nat(m.wrapping_shl(n)),
                (Op::Shr, Value::Nat(m), Value::Nat(n)) => Value::Nat(m.wrapping_shr(n)),
                (Op::And, Value::Bool(p), Value::Bool(q)) => Value::Bool(p && q),
                (Op::Or, Value::Bool(p), Value::Bool(q)) => Value::Bool(p || q),
                (Op::Lt, Value::Nat(m), Value::Nat(n)) => Value::Bool(m < n),
                (Op::Min, Value::Nat(m), Value::Nat(n)) => Value::Nat(m.min(n)),
                (Op::Max, Value::Nat(m), Value::Nat(n)) => Value::Nat(m.max(n)),
                (Op::Eq, Value::Nat(m), Value::Nat(n)) => Value::Bool(m == n),
                (Op::Eq, Value::Bool(p), Value::Bool(q)) => Value::Bool(p == q),
                (Op::Eq, Value::Str(a), Value::Str(b)) => Value::Bool(a == b),
                // Conversions keep the bits, as the net's `.CV` does.
                (Op::ToW32, Value::Nat(n), _) => Value::W32(n),
                (Op::NatU, Value::W32(bits), _) => Value::Nat(bits),
                // W32: the ops that read the bits the same either way, then the ones that don't.
                (Op::BitAnd, Value::W32(m), Value::W32(n)) => Value::W32(m & n),
                (Op::BitOr, Value::W32(m), Value::W32(n)) => Value::W32(m | n),
                (Op::BitXor, Value::W32(m), Value::W32(n)) => Value::W32(m ^ n),
                (Op::Shl, Value::W32(m), Value::W32(n)) => Value::W32(m.wrapping_shl(n)),
                (Op::Eq, Value::W32(m), Value::W32(n)) => Value::Bool(m == n),
                (Op::Word(w, mode), Value::W32(m), Value::W32(n)) => match word(*w, *mode, m, n) {
                    Some(v) => v,
                    None => return self.error(e.pos, format!("overflow or division by zero: ({} {}w {}w)", op.symbol(), m as i32, n as i32)),
                },
                _ => unreachable!("the checker allows `{}` only on these kinds", op.symbol()),
            },
            ExprKind::Array(form, args) => {
                let mut values = Vec::new();
                for a in args {
                    values.push(self.eval(env, a)?);
                }
                if matches!(values.first(), Some(Value::Str(_))) {
                    self.text(*form, e.pos, values)?
                } else {
                    self.array(*form, e.pos, values)?
                }
            }
            ExprKind::If(c, then, otherwise) => match self.eval(env, c)? {
                Value::Bool(true) => self.eval(env, then)?,
                Value::Bool(false) => self.eval(env, otherwise)?,
                _ => unreachable!("the checker allows `if` only on a Bool"),
            },
            // Value k takes arm k if there is one, and the default, with n bound to k, otherwise,
            // as a table does (runtime-notes §5).
            ExprKind::Match(scrutinee, arms, n, default) => {
                let Value::Nat(k) = self.eval(env, scrutinee)? else {
                    unreachable!("the checker allows `match` only on a Nat")
                };
                match arms.get(k as usize) {
                    Some(arm) => self.eval(env, arm)?,
                    None => self.eval_with(env, n, Value::Nat(k), default)?,
                }
            }
            ExprKind::MatchAdt(scrutinee, arms) => self.match_adt(env, scrutinee, arms)?,
            // A marker is admissible: it changes nothing.
            ExprKind::Mark(_, inner) => self.eval(env, inner)?,
        })
    }

    fn nat_at(&self, v: Value<'a>, what: &str) -> u32 {
        match v {
            Value::Nat(n) => n,
            _ => unreachable!("the checker allows {what} only on a Nat"),
        }
    }

    // The tail of `println` is a line stream. `(end)` is the empty Nat stream, and it is also the
    // empty line stream.
    fn lines_at(&self, env: &mut Env<'a>, e: &'a Expr) -> Result<Vec<Rc<str>>, Stop> {
        match self.eval(env, e)? {
            Value::Lines(xs) => Ok(xs),
            Value::Stream(xs) if xs.is_empty() => Ok(Vec::new()),
            _ => unreachable!("the checker allows this only on Lines"),
        }
    }

    fn array_at(&self, v: Value<'a>) -> Rc<Vec<u32>> {
        match v {
            Value::Array(xs) => xs,
            _ => unreachable!("the checker allows this only on an Array"),
        }
    }

    fn array(&self, form: ArrayForm, pos: usize, args: Vec<Value<'a>>) -> Eval<'a> {
        match form {
            ArrayForm::New => {
                let len = self.nat_at(args[0].clone(), "array length");
                let fill = match args.get(1) {
                    Some(v) => self.nat_at(v.clone(), "array fill"),
                    None => 0,
                };
                Ok(Value::Array(Rc::new(vec![fill; len as usize])))
            }
            ArrayForm::Len => Ok(Value::Nat(self.array_at(args[0].clone()).len() as u32)),
            ArrayForm::Get => {
                let xs = self.array_at(args[0].clone());
                let i = self.nat_at(args[1].clone(), "index") as usize;
                match xs.get(i) {
                    Some(v) => Ok(Value::Nat(*v)),
                    None => self.error(pos, format!("get out of bounds: index {i}, length {}", xs.len())),
                }
            }
            ArrayForm::Push => {
                let mut xs = (*self.array_at(args[0].clone())).clone();
                xs.push(self.nat_at(args[1].clone(), "push"));
                Ok(Value::Array(Rc::new(xs)))
            }
            ArrayForm::Set => {
                let mut xs = (*self.array_at(args[0].clone())).clone();
                let i = self.nat_at(args[1].clone(), "index") as usize;
                let v = self.nat_at(args[2].clone(), "set");
                match xs.get_mut(i) {
                    Some(slot) => {
                        *slot = v;
                        Ok(Value::Array(Rc::new(xs)))
                    }
                    None => self.error(pos, format!("set out of bounds: index {i}, length {}", xs.len())),
                }
            }
            ArrayForm::Pop => {
                let mut xs = (*self.array_at(args[0].clone())).clone();
                match xs.pop() {
                    Some(v) => Ok(Value::Pair(Box::new(Value::Nat(v)), Box::new(Value::Array(Rc::new(xs))))),
                    None => self.error(pos, "pop on empty array"),
                }
            }
        }
    }

    // The same forms as arrays, on UTF-8. Indexes are scalar values, so `é` is one, not two bytes.
    fn text(&self, form: ArrayForm, pos: usize, args: Vec<Value<'a>>) -> Eval<'a> {
        let Value::Str(text) = args[0].clone() else { unreachable!("caller checks for a string") };
        match form {
            ArrayForm::New => unreachable!("`array` builds an Array"),
            ArrayForm::Len => Ok(Value::Nat(text.chars().count() as u32)),
            ArrayForm::Get => {
                let i = self.nat_at(args[1].clone(), "index") as usize;
                match text.chars().nth(i) {
                    Some(c) => Ok(Value::Nat(c as u32)),
                    None => self.error(pos, format!("get out of bounds: index {i}, length {}", text.chars().count())),
                }
            }
            ArrayForm::Push => {
                let n = self.nat_at(args[1].clone(), "push");
                let Some(ch) = char::from_u32(n) else {
                    return self.error(pos, format!("{n:#x} is not a Unicode scalar"));
                };
                let mut owned = text.to_string();
                owned.push(ch);
                Ok(Value::Str(Rc::from(owned.as_str())))
            }
            ArrayForm::Set => {
                let i = self.nat_at(args[1].clone(), "index") as usize;
                let n = self.nat_at(args[2].clone(), "set");
                let Some(ch) = char::from_u32(n) else {
                    return self.error(pos, format!("{n:#x} is not a Unicode scalar"));
                };
                let mut chars: Vec<char> = text.chars().collect();
                match chars.get_mut(i) {
                    Some(slot) => {
                        *slot = ch;
                        let owned: String = chars.into_iter().collect();
                        Ok(Value::Str(Rc::from(owned.as_str())))
                    }
                    None => self.error(pos, format!("set out of bounds: index {i}, length {}", text.chars().count())),
                }
            }
            ArrayForm::Pop => match text.chars().next_back() {
                Some(ch) => {
                    let rest = &text[..text.len() - ch.len_utf8()];
                    Ok(Value::Pair(Box::new(Value::Nat(u32::from(ch))), Box::new(Value::Str(Rc::from(rest)))))
                }
                None => self.error(pos, "pop on empty string"),
            },
        }
    }
}

// A W32 operation, as the net computes it: `U` reads the bits unsigned and `S` signed, and both are
// checked; `Wrap` is mod 2^32. None for overflow or division by zero (or `-2^31 /s -1`).
fn word<'a>(w: WordOp, mode: Mode, m: u32, n: u32) -> Option<Value<'a>> {
    let (i, j) = (m as i32, n as i32);
    let bits = |r: Option<i32>| r.map(|x| x as u32);
    let w32 = |r: Option<u32>| r.map(Value::W32);
    match (w, mode) {
        (WordOp::Add, Mode::Wrap) => w32(Some(m.wrapping_add(n))),
        (WordOp::Sub, Mode::Wrap) => w32(Some(m.wrapping_sub(n))),
        (WordOp::Mul, Mode::Wrap) => w32(Some(m.wrapping_mul(n))),
        (_, Mode::Wrap) => unreachable!("only + - * wrap"),
        (WordOp::Add, Mode::U) => w32(m.checked_add(n)),
        (WordOp::Add, Mode::S) => w32(bits(i.checked_add(j))),
        (WordOp::Sub, Mode::U) => w32(m.checked_sub(n)),
        (WordOp::Sub, Mode::S) => w32(bits(i.checked_sub(j))),
        (WordOp::Mul, Mode::U) => w32(m.checked_mul(n)),
        (WordOp::Mul, Mode::S) => w32(bits(i.checked_mul(j))),
        (WordOp::Div, Mode::U) => w32(m.checked_div(n)),
        (WordOp::Div, Mode::S) => w32(bits(i.checked_div(j))),
        (WordOp::Mod, Mode::U) => w32(m.checked_rem(n)),
        (WordOp::Mod, Mode::S) => w32(bits(i.checked_rem(j))),
        (WordOp::Lt, Mode::U) => Some(Value::Bool(m < n)),
        (WordOp::Lt, Mode::S) => Some(Value::Bool(i < j)),
        (WordOp::Min, Mode::U) => w32(Some(m.min(n))),
        (WordOp::Min, Mode::S) => w32(Some(i.min(j) as u32)),
        (WordOp::Max, Mode::U) => w32(Some(m.max(n))),
        (WordOp::Max, Mode::S) => w32(Some(i.max(j) as u32)),
        // The count is taken mod 32, as the net's `.SR` does; `S` shifts in copies of the top bit.
        (WordOp::Shr, Mode::U) => w32(Some(m.wrapping_shr(n))),
        (WordOp::Shr, Mode::S) => w32(Some((i >> (n & 31)) as u32)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::parse;
    use crate::check::check;

    // Checks src, runs its main and prints the result.
    fn eval(src: &str) -> String {
        let mut module = parse(src).unwrap();
        check(src, &mut module).unwrap();
        match run(src, &module) {
            Ok(v) => v.to_string(),
            Err(e) => e.0,
        }
    }

    // Constructor counts on a list of two: `C 1 (C 2 N)` builds one nullary and two two-field
    // constructors, and `size` matches each of the three once.
    #[test]
    fn counts_constructors_by_field_count() {
        let src = "(data L (N) (C Nat L))
            (def (size (xs L)) Nat (match xs ((N) 0) ((C x rest) (+ 1 (size rest)))))
            (def (main) Nat (size (C 1 (C 2 N))))";
        let mut module = parse(src).unwrap();
        check(src, &mut module).unwrap();
        let (result, counts) = run_counting(src, &module);
        assert_eq!(result.unwrap().to_string(), "#2u");
        assert_eq!(counts.built, BTreeMap::from([(0, 1), (2, 2)]));
        assert_eq!(counts.matched, BTreeMap::from([(0, 1), (2, 2)]));
    }

    // A program whose main has type t and body e.
    fn main(t: &str, e: &str) -> String {
        format!("(def (main) {t} {e})")
    }

    #[test]
    fn recursion() {
        let fib = "
            (def (fib (n Nat)) Nat
              (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
            (def (main) Nat (fib 20))
        ";
        assert_eq!(eval(fib), "#6765u");
        let even = "
            (def (even (n Nat)) Bool (match n (0 true) (n (odd (- n 1)))))
            (def (odd (n Nat)) Bool (match n (0 false) (n (even (- n 1)))))
            (def (main) Bool (even 7))
        ";
        assert_eq!(eval(even), "#false");
    }

    #[test]
    fn functions() {
        let twice = "(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))\n";
        assert_eq!(eval(&format!("{twice}{}", main("Nat", "(twice (fn (x Nat) (+ x x)) 3)"))), "#12u");
        // A definition passed as a value. A partial application such as `(add 5)` is a closure, so
        // `twice`, which shares its function, can't take one (`check`, step 4 of quantities).
        let add5 = "(def (add5 (b Nat)) Nat (+ 5 b))\n";
        assert_eq!(eval(&format!("{twice}{add5}{}", main("Nat", "(twice add5 1)"))), "#11u");
        let add = "(def (add (a Nat) (b Nat)) Nat (+ a b))\n";
        assert_eq!(eval(&format!("{add}{}", main("Nat", "((add 5) 1)"))), "#6u");
        // A closure keeps the variables it captured, even after they go out of scope.
        assert_eq!(eval(&main("Nat", "((let (y 4) (fn (x Nat) (+ x y))) 1)")), "#5u");
        assert_eq!(eval(&main("(-> Nat Nat)", "(fn (x Nat) x)")), "<function>");
    }

    #[test]
    fn data() {
        let swap = "(def (swap (p (Pair Nat Bool))) (Pair Bool Nat) (let ((a b) p) (pair b a)))\n";
        assert_eq!(eval(&format!("{swap}{}", main("(Pair Bool Nat)", "(swap (pair 4 true))"))), "(#true #4u)");
        assert_eq!(eval(&main("Bool", "(== (< 1 2) (== 3 3))")), "#true");
        assert_eq!(eval(&main("Nat", "(min 4 1)")), "#1u");
        assert_eq!(eval(&main("Nat", "(max 4 1)")), "#4u");
        assert_eq!(eval(&main("Nat", "(+ 4294967295 2)")), "1:17: overflow: 4294967295 + 2");
        assert_eq!(eval(&main("Nat", "(* 65536 65536)")), "1:17: overflow: 65536 * 65536");
        assert_eq!(eval(&main("Nat", "(- 2 3)")), "1:17: overflow: 2 - 3");
    }

    #[test]
    fn matches_and_ifs() {
        let m = |k: u32| eval(&main("Nat", &format!("(match {k} (0 10) (1 11) (n (+ n 100)))")));
        assert_eq!((m(0), m(1), m(5)), ("#10u".to_string(), "#11u".to_string(), "#105u".to_string()));
        // Only the chosen arm runs, so the overflow in the other one never happens.
        assert_eq!(eval(&main("Nat", "(if true 1 (- 0 1))")), "#1u");
        assert_eq!(eval(&main("Nat", "(match 0 (0 1) (n (- 0 1)))")), "#1u");
    }

    #[test]
    fn scope() {
        assert_eq!(eval(&main("Bool", "(let (x 1) (let (x true) x))")), "#true");
        assert_eq!(eval("(def (f (n Nat)) Nat n)\n(def (main) Bool (let (f true) f))"), "#true");
        assert_eq!(eval(&main("Nat", "(mark (from loop) (+ 1 (mark x 2)))")), "#3u");
    }

    #[test]
    fn gives_up() {
        let src = "(def (loop (n Nat)) Nat (loop n))\n(def (main) Nat (loop 0))";
        let mut module = parse(src).unwrap();
        check(src, &mut module).unwrap();
        assert!(run_limited(src, &module, Limits { calls: 1000, depth: 100 }).is_none());
        assert!(run_limited(src, &module, Limits { calls: 100, depth: 1000 }).is_none());
        // main and three calls of f, each inside the one before.
        let src = "(def (f (n Nat)) Nat (match n (0 0) (n (f (- n 1)))))\n(def (main) Nat (f 2))";
        let module = parse(src).unwrap();
        let limited = |calls, depth| run_limited(src, &module, Limits { calls, depth }).map(|r| r.unwrap().to_string());
        assert_eq!(limited(3, 10), None);
        assert_eq!(limited(10, 3), None);
        assert_eq!(limited(4, 4).as_deref(), Some("#0u"));
    }

    #[test]
    fn arrays() {
        assert_eq!(eval(&main("Array", "(array 3)")), "[#0u #0u #0u]");
        assert_eq!(eval(&main("Array", "(array 3 7)")), "[#7u #7u #7u]");
        assert_eq!(eval(&main("Nat", "(len (push (array 2 1) 9))")), "#3u");
        assert_eq!(eval(&main("Nat", "(get (set (array 2 0) 1 4) 1)")), "#4u");
        assert_eq!(
            eval(&main("(Pair Nat Nat)", "(let ((v a) (pop (push (push (array 0 0) 3) 5))) (pair v (len a)))")),
            "(#5u #1u)"
        );
        // A second use sees the array from before the write, because writes clone.
        assert_eq!(eval(&main("Nat", "(let (ω a (array 2 1)) (+ (get a 0) (len a)))")), "#3u");
        assert!(eval(&main("Nat", "(get (array 1 0) 3)")).contains("out of bounds"));
        assert!(eval(&main("Nat", "(let ((v _) (pop (array 0 0))) v)")).contains("pop on empty array"));
    }

    #[test]
    fn streams() {
        assert_eq!(eval(&main("Stream", "(end)")), "*");
        assert_eq!(eval(&main("Stream", "(link 1 (link 2 (end)))")), "(#1u (#2u *))");
        assert_eq!(eval(&main("Nat", "(let ((x xs) (link 7 (link 8 (end)))) x)")), "#7u");
        assert_eq!(eval(&main("Stream", "(let ((x xs) (link 7 (link 8 (end)))) xs)")), "(#8u *)");
        assert_eq!(eval(&main("Stream", "(print 1 (print 2))")), "(#1u (#2u *))");
        assert_eq!(eval(&main("Nat", "(len \"é\")")), "#1u");
        assert_eq!(eval(&main("Nat", "(len \"e\\u{301}\")")), "#2u");
        assert_eq!(eval(&main("String", "(cat \"a\" \"b\")")), "\"ab\"");
        assert_eq!(eval(&main("Nat", "(get \"é\" 0)")), "#233u");
        assert_eq!(eval(&main("Lines", "(println \"hi\" (println \"there\"))")), "(\"hi\" (\"there\" *))");
        assert_eq!(
            eval(&main("Lines", "(let ((s _) (readln (println \"yo\"))) (println (cat s \"!\")))")),
            "(\"yo!\" *)"
        );
        assert_eq!(
            eval(&main("Stream", "(let ((n s) (read (link 4 (link 5 (end))))) (print n s))")),
            "(#4u (#5u *))"
        );
        assert!(eval(&main("Nat", "(let ((n _) (read (end))) n)")).contains("read on an empty stream"));
    }
}
