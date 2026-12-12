//! Stage 4, lowering: checked definitions to a flat list of definitions that map directly onto
//! nets (runtime-notes §8, "The first compiler").
//!
//! What lowering does:
//! - **Each `match` and `if` becomes a table.** Its arms are lifted into definitions of their own,
//!   which take the arms' free variables as one tuple, `env`. A plain arm's root is `(env r)` and
//!   the default's is `(n (env r))`, as the runtime's tables expect (runtime-notes §5). An `if` is the
//!   exact table `[else then]`, and a match on a data type's constructors is the exact table of its
//!   constructors: exact tables have no default, so every arm is plain (`net::Table`).
//! - **A dispatcher's table is used at its call sites.** A dispatcher is a definition whose body is a
//!   `match` or `if` on one of its parameters. A call that gives it all its arguments becomes its
//!   table directly, with the other arguments as `env`, which saves expanding the definition.
//! - **Calls to definitions are told apart from calls to unknown functions.** `(f a b)` with `f` a
//!   definition becomes `Call`, which the emitter writes as `@f ~ (a (b r))`. Any number of
//!   arguments up to `f`'s parameters works, because definitions are curried.
//! - **λs stay where they are,** because functions are nets (runtime-notes §8). `((fn (x T) b) a)`
//!   becomes a `let`.
//!
//! An arm that mentions the matched variable gets its value: in arm `k` the variable is the literal
//! `k`, and in the default it is the value the default receives.
//!
//! Generated names contain `.`, which source names can't, so they never clash: `f.0`, `f.1`, … for
//! a dispatcher's arms and `f.n` for its default, `f.m1.0`, … for the first other table in `f`, and
//! `_.i` for an unnamed parameter. Each definition records where it came from (`Origin`).

use std::collections::HashMap;
use std::fmt;

use lang::{AdtArm, ArrayForm, Def, Expr, ExprKind, Module, Op, Pattern};

use crate::data::{self, Datas};

// A parameter in a definition's root: one name, or a tuple of names passed as nested `CON`s.
// A name `_` is never used, and the emitter erases what arrives there.
#[derive(Clone, Debug, PartialEq)]
pub enum Param {
    Name(String),
    Tuple(Vec<String>),
}

// Which part of a source definition a lowered definition came from.
#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    Def,
    Arm(usize),
    Default,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Origin {
    pub def: String, // the source definition
    pub part: Part,
    pub pos: usize, // byte offset of the definition, or of the arm's body, in the source
}

// A lowered definition. Its root is its parameters as a right-nested chain of `CON`s ending in the
// result, `(p1 (p2 … r))`, or just the result when there are none.
#[derive(Clone, Debug, PartialEq)]
pub struct LDef {
    pub name: String,
    pub params: Vec<Param>,
    pub body: LExpr,
    pub origin: Origin,
    // The binders a `DUP` may copy, from the source definition (`lang::Def::shared`). Arms and
    // lifted λs share their definition's list: their parameters are its variables, by name.
    pub shared: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum LExpr {
    Var(String),
    Nat(u32),
    W32(u32),
    Bool(bool),
    Str(String),
    Cat(Box<LExpr>, Box<LExpr>),
    Call(String, Vec<LExpr>),    // a definition applied to its first arguments, possibly none
    App(Box<LExpr>, Box<LExpr>), // an unknown function applied to one argument
    Fn(String, Box<LExpr>),
    Let(Pattern, Box<LExpr>, Box<LExpr>),
    Pair(Box<LExpr>, Box<LExpr>),
    // A constructor with fields: tag, first field, and the rest (`*` for one field, the second field
    // for two, a pair chain for more). Emitted as `<tag a b>` (proposals/done/constructor-labels.md).
    Ctor(u32, Box<LExpr>, Box<LExpr>),
    Op(Op, Box<LExpr>, Box<LExpr>),
    Array(ArrayForm, Vec<LExpr>),
    End,
    Link(Box<LExpr>, Box<LExpr>),
    Print(Box<LExpr>, Box<LExpr>),
    Read(Box<LExpr>),
    PrintLn(Box<LExpr>, Box<LExpr>),
    ReadLn(Box<LExpr>),
    // The value, the branch definitions, env, and whether the table is exact: no default, so no
    // branch receives the value (`net::Table`).
    Table(Box<LExpr>, Vec<String>, Vec<LExpr>, bool),
}

// A dispatcher: which parameter it matches on, its table's branches, and whether the table is exact.
struct Dispatcher {
    param: usize,
    branches: Vec<String>,
    exact: bool,
}

// Lowers a checked module. Markers are stripped first.
pub fn lower(module: Module) -> Vec<LDef> {
    let datas = Datas::new(module.datas);
    let defs: Vec<Def> = module.defs.into_iter().map(Def::strip_marks).map(name_unnamed_params).collect();
    // Source arity (before the dummy `_` on nullary defs). Emit needs `@f ~ (#0u r)` for those.
    let arity: HashMap<&str, usize> = defs.iter().map(|d| (d.name.as_str(), d.params.len())).collect();
    let dispatchers: HashMap<&str, Dispatcher> =
        defs.iter().filter_map(|d| dispatcher(d).map(|disp| (d.name.as_str(), disp))).collect();
    let mut out = Vec::new();
    for def in &defs {
        let mut lowerer = Lowerer {
            datas: &datas,
            arity: &arity,
            dispatchers: &dispatchers,
            def: &def.name,
            shared: &def.shared,
            scope: Vec::new(),
            tables: 0,
            lifted: Vec::new(),
        };
        out.push(lowerer.def(def));
        out.append(&mut lowerer.lifted);
    }
    lift_closed_lambdas(&mut out);
    out
}

// Gives each `_` parameter a name, `_.i`, so that a dispatcher can pass it on in `env`.
fn name_unnamed_params(mut def: Def) -> Def {
    for (i, (x, _)) in def.params.iter_mut().enumerate() {
        if x == "_" {
            *x = format!("_.{i}");
        }
    }
    def
}

fn dispatcher(def: &Def) -> Option<Dispatcher> {
    let (scrutinee, branches, exact) = match &def.body.kind {
        ExprKind::Match(s, arms, _, _) => (s, branch_names(&def.name, arms.len()), false),
        ExprKind::If(c, _, _) => (c, exact_names(&def.name, 2), true),
        _ => return None,
    };
    let ExprKind::Var(x, _) = &scrutinee.kind else { return None };
    let param = def.params.iter().position(|(y, _)| y == x)?;
    Some(Dispatcher { param, branches, exact })
}

// The branches of a table with the given number of plain arms: `prefix.0`, `prefix.1`, …, then
// the default, `prefix.n`.
fn branch_names(prefix: &str, arms: usize) -> Vec<String> {
    (0..arms).map(|k| format!("{prefix}.{k}")).chain([format!("{prefix}.n")]).collect()
}

// The branches of an exact table, which has no default: `prefix.0`, …, `prefix.(arms - 1)`.
fn exact_names(prefix: &str, arms: usize) -> Vec<String> {
    (0..arms).map(|k| format!("{prefix}.{k}")).collect()
}

struct Lowerer<'a> {
    datas: &'a Datas,
    arity: &'a HashMap<&'a str, usize>,
    dispatchers: &'a HashMap<&'a str, Dispatcher>,
    def: &'a str, // the source definition being lowered
    shared: &'a [String], // its binders a `DUP` may copy
    // The local variables in scope, innermost last. A local known to hold a literal, such as the
    // matched variable inside an arm, carries it, and its uses become that literal.
    scope: Vec<(String, Option<LExpr>)>,
    tables: usize,      // tables made so far in this definition, other than a dispatcher's own
    lifted: Vec<LDef>, // the arms lifted out of this definition
}

/// Whether a match arm with these parameters so far takes no env tuple: it has a fields pattern and
/// the table's env is empty, so the runtime hands it CON(payload, r) (`net::Table::empty_env`). An arm
/// without fields always takes the env, even an empty one, `*`, as on any exact table.
fn fields_only(params: &[Param], env: &[String]) -> bool {
    !params.is_empty() && env.is_empty()
}

impl Lowerer<'_> {
    fn def(&mut self, def: &Def) -> LDef {
        self.scope = def.params.iter().map(|(x, _)| (x.clone(), None)).collect();
        let body = match self.dispatchers.get(def.name.as_str()) {
            Some(d) => {
                let env = def.params.iter().enumerate().filter(|&(i, _)| i != d.param).map(|(_, (x, _))| x.clone());
                self.table(&def.body, &def.name, Some(env.collect()))
            }
            None => self.expr(&def.body),
        };
        let mut params: Vec<Param> = def.params.iter().map(|(x, _)| Param::Name(x.clone())).collect();
        // A true nullary `@f = body` leaves a bare REF in the result. Keep an unused `_` so calls
        // can meet `@f ~ (#0u r)` (same trick as `constants.rs` for fully-baked copies).
        // `main` is the boot root, not a call site — leave it parameter-free.
        if params.is_empty() && def.name != "main" {
            params.push(Param::Name("_".into()));
        }
        LDef { name: def.name.clone(), params, body, origin: self.origin(Part::Def, def.pos), shared: def.shared.clone() }
    }

    /// Zero-arg source defs take a dummy `#0u` at each call site. Extra args past that dummy are
    /// left for `apply_rest` (e.g. `(k 5)` when `k : → (Nat → Nat)`).
    fn call_args(&self, g: &str, args: Vec<LExpr>) -> Vec<LExpr> {
        if self.arity.get(g).copied() == Some(0) {
            let mut with_dummy = vec![LExpr::Nat(0)];
            with_dummy.extend(args);
            with_dummy
        } else {
            args
        }
    }

    fn origin(&self, part: Part, pos: usize) -> Origin {
        Origin { def: self.def.to_string(), part, pos }
    }

    fn local(&self, x: &str) -> Option<&Option<LExpr>> {
        self.scope.iter().rev().find(|(y, _)| y == x).map(|(_, value)| value)
    }

    // Lowers e with x in scope.
    fn under(&mut self, x: &str, e: &Expr) -> LExpr {
        self.scope.push((x.to_string(), None));
        let lowered = self.expr(e);
        self.scope.pop();
        lowered
    }

    fn expr(&mut self, e: &Expr) -> LExpr {
        lang::deep(|| self.expr_node(e))
    }

    fn expr_node(&mut self, e: &Expr) -> LExpr {
        let boxed = |this: &mut Self, e: &Expr| Box::new(this.expr(e));
        match &e.kind {
            ExprKind::Var(x, _) => match self.local(x) {
                Some(Some(literal)) => literal.clone(),
                Some(None) => LExpr::Var(x.clone()),
                None => match self.datas.ctor(x) {
                    // A constructor on its own: its tag, or λs over its fields.
                    Some(ctor) => data::construct(x, ctor, Vec::new()),
                    None => LExpr::Call(x.clone(), self.call_args(x, Vec::new())),
                },
            },
            ExprKind::Nat(n) => LExpr::Nat(*n),
            ExprKind::W32(bits) => LExpr::W32(*bits),
            ExprKind::Bool(b) => LExpr::Bool(*b),
            ExprKind::Str(s) => LExpr::Str(s.clone()),
            ExprKind::Cat(a, b) => LExpr::Cat(boxed(self, a), boxed(self, b)),
            ExprKind::App(..) => self.app(e),
            ExprKind::Fn(_, x, _, body) => LExpr::Fn(x.clone(), Box::new(self.under(x, body))),
            ExprKind::Let(_, pattern, value, body) => {
                let value = boxed(self, value);
                let names = match pattern {
                    Pattern::Name(x) => vec![x.clone()],
                    Pattern::Pair(x, y) => vec![x.clone(), y.clone()],
                };
                let depth = self.scope.len();
                self.scope.extend(names.into_iter().map(|x| (x, None)));
                let body = boxed(self, body);
                self.scope.truncate(depth);
                LExpr::Let(pattern.clone(), value, body)
            }
            ExprKind::Pair(a, b) => LExpr::Pair(boxed(self, a), boxed(self, b)),
            // A vector is nested pairs, (pair a (pair b c)), and a vector of one value is the value.
            ExprKind::Vec(items) => {
                let mut items = items.iter().rev().map(|a| self.expr(a));
                let last = items.next().expect("a vector has at least one value");
                items.fold(last, |rest, a| LExpr::Pair(Box::new(a), Box::new(rest)))
            }
            ExprKind::MatchLength(..) => unreachable!("specialization decides every match on a length"),
            ExprKind::SortVec(..) => unreachable!("deferred expansion replaces every `(sort v)` before lowering"),
            ExprKind::TopVec(..) => unreachable!("deferred expansion replaces every `(top k v)` before lowering"),
            ExprKind::Op(op, a, b) => LExpr::Op(*op, boxed(self, a), boxed(self, b)),
            ExprKind::Array(form, args) => LExpr::Array(*form, args.iter().map(|a| self.expr(a)).collect()),
            ExprKind::End => LExpr::End,
            ExprKind::Link(a, s) => LExpr::Link(boxed(self, a), boxed(self, s)),
            ExprKind::Print(n, s) => LExpr::Print(boxed(self, n), boxed(self, s)),
            ExprKind::Read(s) => LExpr::Read(boxed(self, s)),
            ExprKind::PrintLn(n, s) => LExpr::PrintLn(boxed(self, n), boxed(self, s)),
            ExprKind::ReadLn(s) => LExpr::ReadLn(boxed(self, s)),
            ExprKind::If(..) | ExprKind::Match(..) => {
                self.tables += 1;
                let prefix = format!("{}.m{}", self.def, self.tables);
                self.table(e, &prefix, None)
            }
            ExprKind::MatchAdt(scrutinee, arms) => self.match_adt(scrutinee, arms),
            ExprKind::Mark(_, inner) => self.expr(inner),
        }
    }

    // `(match t ((C x …) e) …)` → a `SWI` on the scrutinee itself (proposals/done/constructor-labels.md
    // §3.3). A constructor without fields is its tag, so its arm's root is `(env r)` as for any exact
    // table. A constructor with fields is a constructor node, and its arm's root binds the fields in
    // a pattern of their own, `((a b) (env r))`, so a fused call takes them from the node in place.
    // One field is `(x *)`: the node's second slot holds `*`. When no arm uses anything but its
    // fields, the table's env is `*` (`net::Table::empty_env`) and a field arm's root is `((a b) r)`.
    fn match_adt(&mut self, scrutinee: &Expr, arms: &[AdtArm]) -> LExpr {
        let arms = self.datas.arms_by_tag(arms);
        self.tables += 1;
        let prefix = format!("{}.m{}", self.def, self.tables);

        // An exact table: one plain arm per constructor, and no default, since a tag is always one of
        // them.
        let names = exact_names(&prefix, arms.len());

        let mut bodies = Vec::new();
        for (tag, (ctor, arm)) in arms.into_iter().enumerate() {
            let depth = self.scope.len();
            for b in &arm.binders {
                self.scope.push((b.clone(), None));
            }
            let body = self.expr(&arm.body);
            self.scope.truncate(depth);
            let fields = data::arm_fields(ctor, &arm.binders, &prefix);
            bodies.push((tag, arm, fields, body));
        }

        // The arms' free variables, other than their own fields.
        let env = {
            let mut env = Vec::new();
            for (_, arm, _, body) in &bodies {
                extend_unique(&mut env, free_vars(body, &arm.binders));
            }
            env
        };

        for (tag, arm, fields, body) in bodies {
            let origin = self.origin(Part::Arm(tag), arm.pos);
            let mut params: Vec<Param> = fields.into_iter().collect();
            if fields_only(&params, &env) {
                // `?=[…](* r)`: a field arm's root is `((fields) r)`.
            } else {
                params.push(Param::Tuple(env.clone()));
            }
            self.lifted.push(LDef {
                name: names[tag].clone(),
                params,
                body,
                origin,
                shared: self.shared.to_vec(),
            });
        }

        let value = self.expr(scrutinee);
        LExpr::Table(Box::new(value), names, env.into_iter().map(LExpr::Var).collect(), true)
    }

    // An application, taken as a head applied to a list of arguments.
    fn app(&mut self, e: &Expr) -> LExpr {
        let mut args = Vec::new();
        let mut head = e;
        while let ExprKind::App(f, a) = &head.kind {
            args.push(a.as_ref());
            head = f;
        }
        args.reverse();
        let apply_rest = |f: LExpr, rest: Vec<LExpr>| rest.into_iter().fold(f, |f, a| LExpr::App(Box::new(f), Box::new(a)));
        match &head.kind {
            // ((fn (x T) b) a …) is (let (x a) b) applied to the rest.
            ExprKind::Fn(_, x, _, body) => {
                let value = self.expr(args[0]);
                let body = self.under(x, body);
                let rest = args[1..].iter().map(|a| self.expr(a)).collect();
                apply_rest(LExpr::Let(Pattern::Name(x.clone()), Box::new(value), Box::new(body)), rest)
            }
            ExprKind::Var(g, _) if self.local(g).is_none() && let Some(ctor) = self.datas.ctor(g) => {
                let args = args.iter().map(|a| self.expr(a)).collect();
                data::construct(g, ctor, args)
            }
            ExprKind::Var(g, _) if self.local(g).is_none() => {
                let mut now: Vec<LExpr> = args.iter().map(|a| self.expr(a)).collect();
                let source_arity = *self.arity.get(g.as_str()).unwrap_or(&0);
                // Nullary source defs compile with a dummy `_`; each call passes `#0u`.
                now = self.call_args(g, now);
                let effective = if source_arity == 0 { 1 } else { source_arity };
                let rest = now.split_off(now.len().min(effective));
                let call = match self.dispatchers.get(g.as_str()) {
                    Some(d) if now.len() == effective => {
                        let value = now.remove(d.param);
                        LExpr::Table(Box::new(value), d.branches.clone(), now, d.exact)
                    }
                    _ => LExpr::Call(g.clone(), now),
                };
                apply_rest(call, rest)
            }
            _ => {
                let f = self.expr(head);
                let args = args.iter().map(|a| self.expr(a)).collect();
                apply_rest(f, args)
            }
        }
    }

    // A `match` or `if` as a table named by prefix. env is the tuple passed to every branch: given
    // for a dispatcher, whose env is its other parameters, and otherwise the arms' free variables.
    fn table(&mut self, e: &Expr, prefix: &str, env: Option<Vec<String>>) -> LExpr {
        let (scrutinee, arms, binder, default): (&Expr, Vec<&Expr>, &str, &Expr) = match &e.kind {
            ExprKind::Match(s, arms, n, d) => (s, arms.iter().collect(), n, d),
            ExprKind::If(c, then, otherwise) => return self.if_table(c, then, otherwise, prefix, env),
            _ => unreachable!("only a match or an if becomes a table"),
        };
        let value = self.expr(scrutinee);
        // The matched variable, when the value is a local, so arms can be told its value.
        let var = match &scrutinee.kind {
            ExprKind::Var(x, _) if self.local(x).is_some() => Some(x.clone()),
            _ => None,
        };

        let mut bodies = Vec::new();
        for (k, arm) in arms.iter().enumerate() {
            let literal = LExpr::Nat(k as u32);
            if let Some(v) = &var {
                self.scope.push((v.clone(), Some(literal)));
            }
            bodies.push(self.expr(arm));
            if var.is_some() {
                self.scope.pop();
            }
        }

        // The default receives the value. It binds it to its own name, or to the matched
        // variable's when it has none. When both exist and differ, the matched variable is bound
        // to the same value with a `let`, if the default uses it.
        let param = match (binder, &var) {
            ("_", Some(v)) => v.clone(),
            _ => binder.to_string(),
        };
        self.scope.push((param.clone(), None));
        let default_body = match var.as_ref().filter(|v| **v != param) {
            Some(v) => {
                let body = self.under(v, default);
                if free_vars(&body, &[]).contains(v) {
                    LExpr::Let(Pattern::Name(v.clone()), Box::new(LExpr::Var(param.clone())), Box::new(body))
                } else {
                    body
                }
            }
            None => self.expr(default),
        };
        self.scope.pop();

        let env = env.unwrap_or_else(|| {
            let mut env = Vec::new();
            for body in &bodies {
                extend_unique(&mut env, free_vars(body, &[]));
            }
            extend_unique(&mut env, free_vars(&default_body, std::slice::from_ref(&param)));
            env
        });

        let names = branch_names(prefix, arms.len());
        for ((k, body), arm) in bodies.into_iter().enumerate().zip(&arms) {
            let origin = self.origin(Part::Arm(k), arm.pos);
            self.lifted.push(LDef { name: names[k].clone(), params: vec![Param::Tuple(env.clone())], body, origin, shared: self.shared.to_vec() });
        }
        // When the default's name is also in env, the default's own binding hides the outer one, so
        // the outer value is erased there.
        let default_env = env.iter().map(|x| if *x == param { "_".to_string() } else { x.clone() }).collect();
        let origin = self.origin(Part::Default, default.pos);
        self.lifted.push(LDef {
            name: names[arms.len()].clone(),
            params: vec![Param::Name(param), Param::Tuple(default_env)],
            body: default_body,
            origin,
            shared: self.shared.to_vec(),
        });
        LExpr::Table(Box::new(value), names, env.into_iter().map(LExpr::Var).collect(), false)
    }

    // An `if` as the exact table `[else then]`. Neither arm receives the value; when the condition
    // is a local, each arm knows it as a literal.
    fn if_table(&mut self, c: &Expr, then: &Expr, otherwise: &Expr, prefix: &str, env: Option<Vec<String>>) -> LExpr {
        let value = self.expr(c);
        let var = match &c.kind {
            ExprKind::Var(x, _) if self.local(x).is_some() => Some(x.clone()),
            _ => None,
        };
        let arms = [otherwise, then];
        let mut bodies = Vec::new();
        for (k, arm) in arms.iter().enumerate() {
            if let Some(v) = &var {
                self.scope.push((v.clone(), Some(LExpr::Bool(k == 1))));
            }
            bodies.push(self.expr(arm));
            if var.is_some() {
                self.scope.pop();
            }
        }
        let env = env.unwrap_or_else(|| {
            let mut env = Vec::new();
            for body in &bodies {
                extend_unique(&mut env, free_vars(body, &[]));
            }
            env
        });
        let names = exact_names(prefix, 2);
        for ((k, body), arm) in bodies.into_iter().enumerate().zip(arms) {
            let origin = self.origin(Part::Arm(k), arm.pos);
            self.lifted.push(LDef { name: names[k].clone(), params: vec![Param::Tuple(env.clone())], body, origin, shared: self.shared.to_vec() });
        }
        LExpr::Table(Box::new(value), names, env.into_iter().map(LExpr::Var).collect(), true)
    }
}

fn extend_unique(env: &mut Vec<String>, names: Vec<String>) {
    for x in names {
        if !env.contains(&x) {
            env.push(x);
        }
    }
}

// Lambda lifting (`work/quantities.md` §3, step 4): every closed λ, one with no free variables,
// becomes a definition of its own, and the λ becomes a pointer to it, `@f.fn0`. A `DUP` copies a
// pointer as a `REF`, without entering the body, so sharing a closed λ never copies a net with
// `DUP`s inside. A chain of λs, `(fn x (fn y b))`, closed as a whole, becomes one definition with
// both parameters, since definitions are curried. A λ with free variables is a closure and stays
// where it is; the checker never lets one be shared.
//
// `main`'s own body is left alone when it is a λ: it is the program's result, and the reader should
// see the function, not a pointer to it. Lifted definitions follow the one they came from.
fn lift_closed_lambdas(defs: &mut Vec<LDef>) {
    let mut i = 0;
    while i < defs.len() {
        let mut lifter = Lifter {
            prefix: defs[i].name.clone(),
            origin: defs[i].origin.clone(),
            shared: defs[i].shared.clone(),
            count: 0,
            lifted: Vec::new(),
        };
        let body = std::mem::replace(&mut defs[i].body, LExpr::End);
        defs[i].body = match body {
            LExpr::Fn(x, inner) if defs[i].name == "main" => LExpr::Fn(x, Box::new(lifter.expr(*inner))),
            body => lifter.expr(body),
        };
        let n = lifter.lifted.len();
        defs.splice(i + 1..i + 1, lifter.lifted);
        i += 1 + n;
    }
}

struct Lifter {
    prefix: String, // the definition the λs are lifted out of; their names extend it
    origin: Origin,
    shared: Vec<String>,
    count: usize,
    lifted: Vec<LDef>,
}

impl Lifter {
    fn expr(&mut self, e: LExpr) -> LExpr {
        lang::deep(|| self.expr_node(e))
    }

    fn expr_node(&mut self, e: LExpr) -> LExpr {
        let mut go = |e: Box<LExpr>| Box::new(self.expr(*e));
        match e {
            LExpr::Fn(x, body) if free_vars(&LExpr::Fn(x.clone(), body.clone()), &[]).is_empty() => {
                let mut params = vec![Param::Name(x)];
                let mut body = *body;
                while let LExpr::Fn(y, inner) = body {
                    params.push(Param::Name(y));
                    body = *inner;
                }
                let body = self.expr(body);
                let name = format!("{}.fn{}", self.prefix, self.count);
                self.count += 1;
                self.lifted.push(LDef { name: name.clone(), params, body, origin: self.origin.clone(), shared: self.shared.clone() });
                LExpr::Call(name, Vec::new())
            }
            LExpr::Fn(x, body) => LExpr::Fn(x, go(body)),
            LExpr::Var(_) | LExpr::Nat(_) | LExpr::W32(_) | LExpr::Bool(_) | LExpr::Str(_) | LExpr::End => e,
            LExpr::Call(g, args) => LExpr::Call(g, args.into_iter().map(|a| self.expr(a)).collect()),
            LExpr::App(a, b) => LExpr::App(go(a), go(b)),
            LExpr::Pair(a, b) => LExpr::Pair(go(a), go(b)),
            LExpr::Ctor(t, a, b) => LExpr::Ctor(t, go(a), go(b)),
            LExpr::Op(op, a, b) => LExpr::Op(op, go(a), go(b)),
            LExpr::Cat(a, b) => LExpr::Cat(go(a), go(b)),
            LExpr::Array(form, args) => LExpr::Array(form, args.into_iter().map(|a| self.expr(a)).collect()),
            LExpr::Link(a, s) => LExpr::Link(go(a), go(s)),
            LExpr::Print(a, s) => LExpr::Print(go(a), go(s)),
            LExpr::PrintLn(a, s) => LExpr::PrintLn(go(a), go(s)),
            LExpr::Read(s) => LExpr::Read(go(s)),
            LExpr::ReadLn(s) => LExpr::ReadLn(go(s)),
            LExpr::Let(p, value, body) => LExpr::Let(p, go(value), go(body)),
            LExpr::Table(value, names, env, exact) => {
                LExpr::Table(go(value), names, env.into_iter().map(|a| self.expr(a)).collect(), exact)
            }
        }
    }
}

// The free variables of e that are not in bound, in the order they first appear.
pub fn free_vars(e: &LExpr, bound: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    collect_free(e, &mut bound.to_vec(), &mut out);
    out
}

fn collect_free(e: &LExpr, bound: &mut Vec<String>, out: &mut Vec<String>) {
    lang::deep(|| collect_free_node(e, bound, out))
}

fn collect_free_node(e: &LExpr, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match e {
        LExpr::Var(x) => {
            if !bound.contains(x) && !out.contains(x) {
                out.push(x.clone());
            }
        }
        LExpr::Nat(_) | LExpr::W32(_) | LExpr::Bool(_) | LExpr::Str(_) | LExpr::End => {}
        LExpr::Call(_, args) => args.iter().for_each(|a| collect_free(a, bound, out)),
        LExpr::App(a, b) | LExpr::Pair(a, b) | LExpr::Ctor(_, a, b) | LExpr::Op(_, a, b) | LExpr::Cat(a, b) => {
            collect_free(a, bound, out);
            collect_free(b, bound, out);
        }
        LExpr::Array(_, args) => args.iter().for_each(|a| collect_free(a, bound, out)),
        LExpr::Link(a, s) | LExpr::Print(a, s) | LExpr::PrintLn(a, s) => {
            collect_free(a, bound, out);
            collect_free(s, bound, out);
        }
        LExpr::Read(s) | LExpr::ReadLn(s) => collect_free(s, bound, out),
        LExpr::Fn(x, body) => {
            bound.push(x.clone());
            collect_free(body, bound, out);
            bound.pop();
        }
        LExpr::Let(pattern, value, body) => {
            collect_free(value, bound, out);
            let depth = bound.len();
            match pattern {
                Pattern::Name(x) => bound.push(x.clone()),
                Pattern::Pair(x, y) => bound.extend([x.clone(), y.clone()]),
            }
            collect_free(body, bound, out);
            bound.truncate(depth);
        }
        LExpr::Table(value, _, env, _) => {
            collect_free(value, bound, out);
            env.iter().for_each(|a| collect_free(a, bound, out));
        }
    }
}

// Printing, for tests and for reading what lowering did. `@f` is a definition, `(@f a b)` a call
// to it, `(apply g a)` a call to an unknown function, and `(table v [@a @b] [x y])` a table with
// its branches and env. A tuple parameter is written `[x y]`.

impl fmt::Display for Param {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Param::Name(x) => f.write_str(x),
            Param::Tuple(xs) => write!(f, "[{}]", xs.join(" ")),
        }
    }
}

impl fmt::Display for LExpr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        lang::deep(|| self.fmt_node(f))
    }
}

impl LExpr {
    fn fmt_node(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let list = |items: &[LExpr]| items.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(" ");
        match self {
            LExpr::Var(x) => f.write_str(x),
            LExpr::Nat(n) => write!(f, "{n}"),
            LExpr::W32(bits) => write!(f, "{}w", *bits as i32),
            LExpr::Bool(b) => write!(f, "{b}"),
            LExpr::Str(s) => write!(f, "{}", lang::quote(s)),
            LExpr::Cat(a, b) => write!(f, "(cat {a} {b})"),
            LExpr::Call(g, args) if args.is_empty() => write!(f, "@{g}"),
            LExpr::Call(g, args) => write!(f, "(@{g} {})", list(args)),
            LExpr::App(g, a) => write!(f, "(apply {g} {a})"),
            LExpr::Fn(x, body) => write!(f, "(fn {x} {body})"),
            LExpr::Let(p, value, body) => write!(f, "(let ({p} {value}) {body})"),
            LExpr::Pair(a, b) => write!(f, "(pair {a} {b})"),
            LExpr::Ctor(t, a, b) => write!(f, "(ctor {t} {a} {b})"),
            LExpr::Op(op, a, b) => write!(f, "({} {a} {b})", op.symbol()),
            LExpr::Array(form, args) => write!(f, "({} {})", form.symbol(), list(args)),
            LExpr::End => f.write_str("(end)"),
            LExpr::Link(a, s) => write!(f, "(link {a} {s})"),
            LExpr::Print(n, s) => write!(f, "(print {n} {s})"),
            LExpr::Read(s) => write!(f, "(read {s})"),
            LExpr::PrintLn(n, s) => write!(f, "(println {n} {s})"),
            LExpr::ReadLn(s) => write!(f, "(readln {s})"),
            LExpr::Table(value, branches, env, exact) => {
                let branches: Vec<String> = branches.iter().map(|b| format!("@{b}")).collect();
                let exact = if *exact { "=" } else { "" };
                write!(f, "(table{exact} {value} [{}] [{}])", branches.join(" "), list(env))
            }
        }
    }
}

impl fmt::Display for LDef {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let params: Vec<String> = self.params.iter().map(|p| p.to_string()).collect();
        write!(f, "(def {} ({}) {})", self.name, params.join(" "), self.body)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use elaborator::ast::parse;
    use elaborator::check::check;

    // Parses, checks and lowers src, and prints each lowered definition on its own line.
    fn show(src: &str) -> String {
        let mut module = parse(src).unwrap();
        check(src, &mut module).unwrap();
        lower(module).iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn fib_uses_its_table_at_every_call() {
        let src = "
            (def (fib (n Nat)) Nat
              (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
            (def (main) Nat (fib 10))
        ";
        let table = "[@fib.0 @fib.1 @fib.n]";
        assert_eq!(
            show(src),
            format!(
                "(def fib (n) (table n {table} []))\n\
                 (def fib.0 ([]) 0)\n\
                 (def fib.1 ([]) 1)\n\
                 (def fib.n (n []) (+ (table (- n 1) {table} []) (table (- n 2) {table} [])))\n\
                 (def main () (table 10 {table} []))"
            )
        );
    }

    #[test]
    fn dispatchers_pass_their_other_parameters() {
        let src = "(def (f (n Nat) (_ Bool) (k Nat)) Nat (match n (0 k) (m (f (- m 1) true (+ k m)))))";
        assert_eq!(
            show(src),
            "(def f (n _.1 k) (table n [@f.0 @f.n] [_.1 k]))\n\
             (def f.0 ([_.1 k]) k)\n\
             (def f.n (m [_.1 k]) (table (- m 1) [@f.0 @f.n] [true (+ k m)]))"
        );
        // An if is the exact table [else then]: neither arm receives the value.
        assert_eq!(
            show("(def (choose (b Bool) (x Nat)) Nat (if b x 0))"),
            "(def choose (b x) (table= b [@choose.0 @choose.1] [x]))\n\
             (def choose.0 ([x]) 0)\n\
             (def choose.1 ([x]) x)"
        );
    }

    #[test]
    fn a_default_can_hide_a_variable_in_env() {
        assert_eq!(
            show("(def (f (n Nat) (k Nat)) Nat (match n (0 k) (k (+ k 1))))"),
            "(def f (n k) (table n [@f.0 @f.n] [k]))\n\
             (def f.0 ([k]) k)\n\
             (def f.n (k [_]) (+ k 1))"
        );
    }

    #[test]
    fn other_tables_pass_their_free_variables() {
        assert_eq!(
            show("(def (g (x Nat) (y Nat)) Nat (+ y (match x (0 y) (_ 7))))"),
            "(def g (x y) (+ y (table x [@g.m1.0 @g.m1.n] [y])))\n\
             (def g.m1.0 ([y]) y)\n\
             (def g.m1.n (x [y]) 7)"
        );
    }

    #[test]
    fn arms_know_the_matched_value() {
        assert_eq!(
            show("(def (h (n Nat)) Nat (match n (0 n) (1 (+ n n)) (k (+ k n))))"),
            "(def h (n) (table n [@h.0 @h.1 @h.n] []))\n\
             (def h.0 ([]) 0)\n\
             (def h.1 ([]) (+ 1 1))\n\
             (def h.n (k []) (let (n k) (+ k n)))"
        );
    }

    #[test]
    fn calls() {
        let add = "(def (add (a Nat) (b Nat)) Nat (+ a b))\n";
        assert!(show(&format!("{add}(def (main) Nat (add 1 2))")).ends_with("(def main () (@add 1 2))"));
        assert!(show(&format!("{add}(def (main) (-> Nat Nat) (add 1))")).ends_with("(def main () (@add 1))"));
        assert!(show(&format!("{add}(def (main) (-> Nat (-> Nat Nat)) add)")).ends_with("(def main () @add)"));
        // A definition that returns a function, applied to more arguments than it has parameters.
        // Nullary `k` takes a dummy `#0u` (C1); the `5` is applied to the result.
        let k = "(def (k) (-> Nat Nat) (fn (x Nat) x))\n";
        assert!(show(&format!("{k}(def (main) Nat (k 5))")).ends_with("(def main () (apply (@k 0) 5))"));
        // A local function is unknown, even when it shadows a definition. A closed λ is lifted into
        // a definition of its own, so the local holds a pointer to it.
        assert!(
            show(&format!("{add}(def (main) Nat (let (add (fn (x Nat) x)) (add 3)))"))
                .ends_with("(def main () (let (add @main.fn0) (apply add 3)))\n(def main.fn0 (x) x)")
        );
        // A λ applied on the spot is a let.
        assert_eq!(show("(def (main) Nat ((fn (x Nat) (+ x 1)) 2))"), "(def main () (let (x 2) (+ x 1)))");
    }

    #[test]
    fn markers_are_gone() {
        assert_eq!(show("(mark m (def (main) Nat (mark (from here) (+ 1 2))))"), "(def main () (+ 1 2))");
    }

    #[test]
    fn origins() {
        let src = "(def (fib (n Nat)) Nat (match n (0 0) (n n)))";
        let defs = lower(parse(src).unwrap());
        assert_eq!(defs[0].origin, Origin { def: "fib".into(), part: Part::Def, pos: 0 });
        assert_eq!(defs[1].origin.part, Part::Arm(0));
        assert_eq!(defs[2].origin, Origin { def: "fib".into(), part: Part::Default, pos: 41 });
    }
}
