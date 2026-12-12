//! Stage 7, emitting: lowered definitions to `.ic` text, then a net [`Program`] (runtime-notes §8).
//!
//! Each lowered definition becomes one `.ic` definition. Its root is its parameters as a chain of
//! `CON`s ending in the result. Each expression becomes a tree that stands for its value, and every
//! call, operation and table adds a redex. [`compile`](crate::compile_module) assembles that text once into
//! a [`net::syntax::Program`], runs prereduce, and returns it — hosts do not re-parse.
//!
//! **Uses are counted here.** Before the scope of a binder is emitted, its uses in that scope are
//! counted, and the binder becomes:
//! - `*` for no uses;
//! - one wire for one use. A `let` with one use needs no wire at all: its value goes straight to
//!   the use;
//! - a balanced tree of k − 1 `DUP`s for k uses, about log2 k deep, so the copies are ready after
//!   few steps (runtime-notes §8, on span). All of its `DUP`s get the binder's own level, one per
//!   `DUP` site (runtime-notes §8), and [`Emitted::sites`] says which binder each level belongs to.
//!
//! A `let` whose value is a literal, a definition's `REF`, or a static CON tree of those (no wires)
//! writes that tree at each use instead of `DUP`-copying it. That keeps call spines deep enough for
//! fused calls (`CHILD_*`) and costs no interactions to duplicate finished data.
//!
//! Wires are named after their binder, `x.3`, or `r3` for results. Source names can't contain `.`,
//! so neither kind clashes with the other.

use std::collections::HashMap;

use lang::{ArrayForm, Pattern};
use crate::lower::{LDef, LExpr, Param};
use net::syntax::Program;

// The binder that a DUP level was made for.
#[derive(Clone, Debug, PartialEq)]
pub struct Site {
    pub level: u32,
    pub def: String,    // the lowered definition it is in
    pub binder: String, // the name it binds
}

/// Compiler output: a prereduced net [`Program`], plus DUP-site metadata from emitting.
#[derive(Debug)]
pub struct Emitted {
    pub program: Program,
    pub sites: Vec<Site>,
}

impl Emitted {
    /// `.ic` text for the book (printer). Prefer [`Self::program`] when reducing.
    pub fn text(&self) -> String {
        self.program.show_book()
    }
}

/// Emit `.ic` text only (used by unit tests of this stage, and by [`crate::compile_module`]).
pub struct EmitText {
    pub text: String,
    pub sites: Vec<Site>,
}

pub fn emit(defs: &[LDef]) -> EmitText {
    let mut emitter = Emitter {
        sites: Vec::new(),
        def: String::new(),
        wires: 0,
        redexes: Vec::new(),
        scope: Vec::new(),
        counts: UseCounts::default(),
        shared: Vec::new(),
    };
    let text = defs.iter().map(|d| emitter.def(d)).collect::<Vec<_>>().join("\n");
    EmitText { text, sites: emitter.sites }
}

// What a variable in scope stands for.
enum Binding {
    Wires(Vec<String>), // one wire for each use not yet emitted
    Value(String),      // a tree written at each use: a leaf, or a value with exactly one use
}

struct Emitter {
    sites: Vec<Site>,
    // The definition being emitted: its name, a counter for fresh wire names, its redexes so far,
    // and the variables in scope, innermost last.
    def: String,
    wires: usize,
    redexes: Vec<String>,
    scope: Vec<(String, Binding)>,
    // How many times each binder of the definition is used, found in one walk before emitting it.
    counts: UseCounts,
    // The definition's binders a `DUP` may copy, by the checker (`LDef::shared`).
    shared: Vec<String>,
}

impl Emitter {
    // How many times `scope` uses the binder `x`: from the table built for this definition, or, for
    // a scope it doesn't list, by walking `scope`.
    fn uses(&self, x: &str, scope: &LExpr) -> usize {
        self.counts.get(scope, x).unwrap_or_else(|| uses(x, scope))
    }

    fn def(&mut self, d: &LDef) -> String {
        self.def = d.name.clone();
        self.wires = 0;
        self.redexes.clear();
        self.scope.clear();
        self.counts = UseCounts::of(d);
        self.shared = d.shared.clone();
        let params: Vec<String> = d
            .params
            .iter()
            .map(|p| match p {
                Param::Name(x) => self.binder(x, self.uses(x, &d.body)),
                Param::Tuple(xs) => tuple(xs.iter().map(|x| self.binder(x, self.uses(x, &d.body))).collect()),
            })
            .collect();
        let body = self.expr(&d.body);
        self.end_scope(self.scope.len());
        let root = params.into_iter().rev().fold(body, |result, p| format!("({p} {result})"));
        let mut text = format!("@{} = {root}", d.name);
        for redex in &self.redexes {
            text.push_str(&format!("\n  {redex}"));
        }
        text
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.wires += 1;
        format!("{prefix}{}", self.wires)
    }

    fn redex(&mut self, a: String, b: String) {
        self.redexes.push(format!("{a} ~ {b}"));
    }

    // Brings x into scope for the given number of uses, and returns the tree its value must meet:
    // `*`, one wire, or a tree of DUPs at a new level.
    fn binder(&mut self, x: &str, uses: usize) -> String {
        let wires: Vec<String> = (0..uses).map(|_| self.fresh(&format!("{x}."))).collect();
        let tree = match uses {
            0 => "*".to_string(),
            1 => wires[0].clone(),
            _ => {
                // The checker counts uses and emit counts them again, after lowering has moved
                // code around (`work/quantities.md` §2). If emit finds more than one use of a
                // binder the checker allowed only one, a pass duplicated code it shouldn't have,
                // and the `DUP` built here could copy a closure or a console stream.
                debug_assert!(
                    self.shared.iter().any(|y| y == x),
                    "emit copies `{x}` in `{}` {uses} times, but the checker doesn't allow copying it",
                    self.def,
                );
                let level = self.sites.len() as u32 + 1;
                self.sites.push(Site { level, def: self.def.clone(), binder: x.to_string() });
                dup_tree(level, &wires)
            }
        };
        self.scope.push((x.to_string(), Binding::Wires(wires)));
        tree
    }

    // Brings x into scope as the given value, for the given number of uses.
    fn bind_value(&mut self, x: &str, uses: usize, value: String) {
        // One use, or a static tree of leaves: write the tree at each use (no DUP). Static CON
        // spines stay nested under `@call` / table envs so fused calls see `CHILD_*` bits.
        if uses == 1 || (uses > 1 && is_static_data(&value)) {
            self.scope.push((x.to_string(), Binding::Value(value)));
            return;
        }
        let tree = self.binder(x, uses);
        if !(uses == 0 && is_static_data(&value)) {
            self.redex(value, tree);
        }
    }

    // Ends the scopes opened since the scope stack had the given length. Every wire made for a
    // use must have been used, or uses were miscounted.
    fn end_scope(&mut self, depth: usize) {
        for (x, binding) in self.scope.drain(depth..) {
            if let Binding::Wires(wires) = binding {
                debug_assert!(wires.is_empty(), "uses of `{x}` were miscounted");
            }
        }
    }

    fn use_var(&mut self, x: &str) -> String {
        match self.scope.iter_mut().rev().find(|(y, _)| y == x).map(|(_, b)| b) {
            Some(Binding::Wires(wires)) => wires.pop().expect("uses were counted"),
            Some(Binding::Value(value)) => value.clone(),
            None => panic!("`{x}` is not in scope: lowering keeps every variable bound"),
        }
    }

    fn expr(&mut self, e: &LExpr) -> String {
        lang::deep(|| self.expr_node(e))
    }

    fn expr_node(&mut self, e: &LExpr) -> String {
        match e {
            LExpr::Var(x) => self.use_var(x),
            LExpr::Nat(n) => format!("#{n}u"),
            // The runtime's I32 kind holds a W32 until it is renamed; it prints signed.
            LExpr::W32(bits) => format!("#{}", *bits as i32),
            LExpr::Bool(b) => format!("#{b}"),
            LExpr::Str(s) => lang::quote(s),
            LExpr::Cat(a, b) => {
                let (a, b) = (self.expr(a), self.expr(b));
                let r = self.fresh("r");
                self.redex(a, format!("$(.UC {b} {r})"));
                r
            }
            // A bare `@g` as a tree: the REF is never expanded (runtime-notes §9). Constant copies
            // that would be nullary keep a dummy arg instead (`constants.rs`), so they take the
            // branch below. True zero-arg source defs stay rare and still hit this arm.
            LExpr::Call(g, args) if args.is_empty() => format!("@{g}"),
            LExpr::Call(g, args) => {
                let args: Vec<String> = args.iter().map(|a| self.expr(a)).collect();
                let r = self.fresh("r");
                let tree = args.into_iter().rev().fold(r.clone(), |rest, a| format!("({a} {rest})"));
                self.redex(format!("@{g}"), tree);
                r
            }
            LExpr::App(f, a) => {
                let (f, a) = (self.expr(f), self.expr(a));
                let r = self.fresh("r");
                self.redex(f, format!("({a} {r})"));
                r
            }
            LExpr::Fn(x, body) => {
                let depth = self.scope.len();
                let x = self.binder(x, self.uses(x, body));
                let body = self.expr(body);
                self.end_scope(depth);
                format!("({x} {body})")
            }
            LExpr::Let(Pattern::Name(x), value, body) => {
                let value = self.expr(value);
                let depth = self.scope.len();
                self.bind_value(x, self.uses(x, body), value);
                let body = self.expr(body);
                self.end_scope(depth);
                body
            }
            LExpr::Let(Pattern::Pair(x, y), value, body) => {
                let value = self.expr(value);
                let depth = self.scope.len();
                let x = self.binder(x, self.uses(x, body));
                let y = self.binder(y, self.uses(y, body));
                self.redex(value, format!("({x} {y})"));
                let body = self.expr(body);
                self.end_scope(depth);
                body
            }
            LExpr::Pair(a, b) => format!("({} {})", self.expr(a), self.expr(b)),
            LExpr::Ctor(t, a, b) => format!("<{t} {} {}>", self.expr(a), self.expr(b)),
            // A stream is the same net as a pair chain ended by `*`. No operator, no redex.
            LExpr::End => "*".to_string(),
            LExpr::Link(a, s) | LExpr::Print(a, s) | LExpr::PrintLn(a, s) => format!("({} {})", self.expr(a), self.expr(s)),
            // Split one cell. The head and tail wires are the pair that `read` or `readln` returns.
            LExpr::Read(s) | LExpr::ReadLn(s) => {
                let s = self.expr(s);
                let h = self.fresh("h");
                let t = self.fresh("t");
                self.redex(s, format!("({h} {t})"));
                format!("({h} {t})")
            }
            // The first operand meets the OPE's principal port, and the second waits on aux L.
            LExpr::Op(op, a, b) => {
                let (a, b) = (self.expr(a), self.expr(b));
                let r = self.fresh("r");
                self.redex(a, format!("$({} {b} {r})", op.net_symbol()));
                r
            }
            // Memory ops are binary in the net, except `set`, which takes three operands.
            // `len` and `pop` erase a dummy second operand.
            LExpr::Array(form, args) => {
                let args: Vec<String> = args.iter().map(|a| self.expr(a)).collect();
                let r = self.fresh("r");
                match form {
                    ArrayForm::New => {
                        let fill = args.get(1).cloned().unwrap_or_else(|| "#0u".to_string());
                        self.redex(args[0].clone(), format!("$(.NW {fill} {r})"));
                    }
                    ArrayForm::Get | ArrayForm::Push => {
                        self.redex(args[0].clone(), format!("$({} {} {r})", form.net_symbol(), args[1]))
                    }
                    ArrayForm::Len | ArrayForm::Pop => {
                        self.redex(args[0].clone(), format!("$({} #0u {r})", form.net_symbol()))
                    }
                    // Index, then value, then the array, which arrives last and so is held for
                    // the shortest time (`net::interact`, `set`).
                    ArrayForm::Set => {
                        self.redex(args[1].clone(), format!("$(.ST {} ({} {r}))", args[2], args[0]));
                    }
                }
                r
            }
            LExpr::Table(value, branches, env, exact) => {
                let value = self.expr(value);
                let env = tuple(env.iter().map(|a| self.expr(a)).collect());
                let r = self.fresh("r");
                let branches: Vec<String> = branches.iter().map(|b| format!("@{b}")).collect();
                let exact = if *exact { "=" } else { "" };
                self.redex(value, format!("?{exact}[{}]({env} {r})", branches.join(" ")));
                r
            }
        }
    }
}

// A single atom with no wires: a value, a REF or an eraser.
fn is_leaf(tree: &str) -> bool {
    tree.starts_with('#') || tree.starts_with('@') || tree.starts_with('"') || tree == "*"
}

/// A tree that can be written any number of times: leaves, or CONs of only static data (no wires,
/// `$`, or `?`). Each copy is a fresh CON spine in the `.ic`, so call sites keep static child bits.
fn is_static_data(tree: &str) -> bool {
    let t = tree.trim();
    if t.is_empty() {
        return false;
    }
    if is_leaf(t) {
        return true;
    }
    // A pair `(a b)`, or a constructor node `<tag a b>` (proposals/done/constructor-labels.md).
    let ctor = t.starts_with('<') && t.ends_with('>');
    if !ctor && !(t.starts_with('(') && t.ends_with(')')) {
        return false;
    }
    // Split the interior into top-level children and check each. A constructor's tag comes first.
    let mut inner = &t[1..t.len() - 1];
    if ctor {
        let rest = inner.trim_start();
        let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
        if end == 0 || !rest[..end].bytes().all(|c| c.is_ascii_digit()) {
            return false;
        }
        inner = &rest[end..];
    }
    let mut depth = 0i32;
    let mut start = 0;
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'<' => depth += 1,
            b')' | b'>' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            b'"' => {
                // Skip a quoted string atom.
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                if i >= bytes.len() {
                    return false;
                }
            }
            b' ' | b'\t' | b'\n' if depth == 0 => {
                let part = inner[start..i].trim();
                if !part.is_empty() && !is_static_data(part) {
                    return false;
                }
                start = i + 1;
            }
            b'$' | b'?' | b'{' | b'}' => return false,
            _ => {}
        }
        i += 1;
    }
    if depth != 0 {
        return false;
    }
    let part = inner[start..].trim();
    part.is_empty() || is_static_data(part)
}

// The trees as a right-nested chain of CONs, `(a (b c))`, the shape of a tuple parameter. No
// trees make `*`, and one tree is itself.
fn tuple(trees: Vec<String>) -> String {
    let mut trees = trees.into_iter().rev();
    match trees.next() {
        None => "*".to_string(),
        Some(last) => trees.fold(last, |rest, t| format!("({t} {rest})")),
    }
}

// A balanced tree of DUPs at one level, with the wires as its leaves.
fn dup_tree(level: u32, wires: &[String]) -> String {
    if wires.len() == 1 {
        return wires[0].clone();
    }
    let (left, right) = wires.split_at(wires.len() / 2);
    format!("{{{level} {} {}}}", dup_tree(level, left), dup_tree(level, right))
}

// How many times each binder of one definition is used in its scope, for all of them in one walk.
// Asking `uses(x, body)` at every `let` walked the rest of the definition each time, which is
// quadratic in a chain of `let`s such as a large `sort` expands to (`work/pipeline-audit.md` §6).
//
// A binder is found by the address of its scope, the expression it is counted in: a `let`'s or a
// `fn`'s body, or the definition's body for a parameter. The address is a raw pointer used only as
// a name, never followed, and it stays valid because `emit` borrows the definition, unchanged, for
// as long as the table lives.
#[derive(Default)]
struct UseCounts(HashMap<*const LExpr, Vec<(String, usize)>>);

// A subexpression's free variables, with how many times it uses each.
type Free<'e> = HashMap<&'e str, usize>;

impl UseCounts {
    fn of(d: &LDef) -> UseCounts {
        let mut counts = UseCounts::default();
        let free = counts.walk(&d.body);
        let params = d.params.iter().flat_map(|p| match p {
            Param::Name(x) => std::slice::from_ref(x),
            Param::Tuple(xs) => xs.as_slice(),
        });
        let found = params.map(|x| (x.clone(), free.get(x.as_str()).copied().unwrap_or(0))).collect::<Vec<_>>();
        counts.0.entry(&d.body as *const LExpr).or_default().extend(found);
        counts
    }

    fn get(&self, scope: &LExpr, x: &str) -> Option<usize> {
        let found = self.0.get(&(scope as *const LExpr))?;
        found.iter().find(|(y, _)| y == x).map(|&(_, n)| n)
    }

    fn walk<'e>(&mut self, e: &'e LExpr) -> Free<'e> {
        lang::deep(|| self.walk_node(e))
    }

    // The same cases as `uses_node`, for every variable at once.
    fn walk_node<'e>(&mut self, e: &'e LExpr) -> Free<'e> {
        match e {
            LExpr::Var(y) => HashMap::from([(y.as_str(), 1)]),
            LExpr::Nat(_) | LExpr::W32(_) | LExpr::Bool(_) | LExpr::Str(_) | LExpr::End => HashMap::new(),
            LExpr::Cat(a, b)
            | LExpr::App(a, b)
            | LExpr::Pair(a, b)
            | LExpr::Ctor(_, a, b)
            | LExpr::Op(_, a, b)
            | LExpr::Link(a, b)
            | LExpr::Print(a, b)
            | LExpr::PrintLn(a, b) => {
                let a = self.walk(a);
                let b = self.walk(b);
                add(a, b)
            }
            LExpr::Call(_, args) | LExpr::Array(_, args) => self.walk_all(HashMap::new(), args),
            LExpr::Read(s) | LExpr::ReadLn(s) => self.walk(s),
            LExpr::Fn(y, body) => self.scope(body, &[y]),
            LExpr::Let(pattern, value, body) => {
                let body = match pattern {
                    Pattern::Name(y) => self.scope(body, &[y]),
                    Pattern::Pair(y, z) => self.scope(body, &[y, z]),
                };
                let value = self.walk(value);
                add(value, body)
            }
            LExpr::Table(value, _, env, _) => {
                let value = self.walk(value);
                self.walk_all(value, env)
            }
        }
    }

    fn walk_all<'e>(&mut self, mut free: Free<'e>, es: &'e [LExpr]) -> Free<'e> {
        for e in es {
            let more = self.walk(e);
            free = add(free, more);
        }
        free
    }

    // The free variables of `body` once `binders` are bound around it, recording how many times
    // `body` uses each binder.
    fn scope<'e>(&mut self, body: &'e LExpr, binders: &[&String]) -> Free<'e> {
        let mut free = self.walk(body);
        let found: Vec<(String, usize)> =
            binders.iter().map(|x| ((*x).clone(), free.get(x.as_str()).copied().unwrap_or(0))).collect();
        for x in binders {
            free.remove(x.as_str());
        }
        self.0.entry(body as *const LExpr).or_default().extend(found);
        free
    }
}

// Two use counts added. The smaller map goes into the larger, so a long chain whose bodies mention
// many names (a sorting network's) pays only for the smaller side at each step.
fn add<'e>(a: Free<'e>, b: Free<'e>) -> Free<'e> {
    let (mut big, small) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    for (x, n) in small {
        *big.entry(x).or_insert(0) += n;
    }
    big
}

// How many times x is used in e, not counting uses under a binder of the same name.
fn uses(x: &str, e: &LExpr) -> usize {
    lang::deep(|| uses_node(x, e))
}

fn uses_node(x: &str, e: &LExpr) -> usize {
    match e {
        LExpr::Var(y) => (x == y) as usize,
        LExpr::Nat(_) | LExpr::W32(_) | LExpr::Bool(_) | LExpr::Str(_) | LExpr::End => 0,
        LExpr::Cat(a, b) => uses(x, a) + uses(x, b),
        LExpr::Call(_, args) => args.iter().map(|a| uses(x, a)).sum(),
        LExpr::App(a, b) | LExpr::Pair(a, b) | LExpr::Ctor(_, a, b) | LExpr::Op(_, a, b) => uses(x, a) + uses(x, b),
        LExpr::Array(_, args) => args.iter().map(|a| uses(x, a)).sum(),
        LExpr::Link(a, s) | LExpr::Print(a, s) | LExpr::PrintLn(a, s) => uses(x, a) + uses(x, s),
        LExpr::Read(s) | LExpr::ReadLn(s) => uses(x, s),
        LExpr::Fn(y, body) => if x == y { 0 } else { uses(x, body) },
        LExpr::Let(pattern, value, body) => {
            let shadowed = match pattern {
                Pattern::Name(y) => x == y,
                Pattern::Pair(y, z) => x == y || x == z,
            };
            uses(x, value) + if shadowed { 0 } else { uses(x, body) }
        }
        LExpr::Table(value, _, env, _) => uses(x, value) + env.iter().map(|a| uses(x, a)).sum::<usize>(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use elaborator::elaborate;
    use crate::lower::lower;

    fn emit_src(src: &str) -> EmitText {
        emit(&lower(elaborate(src).unwrap()))
    }

    #[test]
    fn fib_matches_the_hand_written_program() {
        let out = emit_src(
            "(def (fib (n Nat)) Nat (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
             (def (main) Nat (fib 10))",
        );
        let table = "?[@fib.0 @fib.1 @fib.n]";
        assert_eq!(
            out.text,
            format!(
                "@fib = (n.1 r2)\n  n.1 ~ {table}(* r2)\n\
                 @fib.0 = (* #0u)\n\
                 @fib.1 = (* #1u)\n\
                 @fib.n = ({{1 n.1 n.2}} (* r7))\n  \
                 n.2 ~ $(.SB #1u r3)\n  r3 ~ {table}(* r4)\n  \
                 n.1 ~ $(.SB #2u r5)\n  r5 ~ {table}(* r6)\n  \
                 r4 ~ $(.CA r6 r7)\n\
                 @main = r1\n  #10u ~ {table}(* r1)"
            )
        );
        assert_eq!(out.sites, vec![Site { level: 1, def: "fib.n".into(), binder: "n".into() }]);
    }

    #[test]
    fn copies_are_balanced_trees() {
        let wires: Vec<String> = (1..=4).map(|i| format!("x.{i}")).collect();
        assert_eq!(dup_tree(3, &wires), "{3 {3 x.1 x.2} {3 x.3 x.4}}");
        assert_eq!(dup_tree(3, &wires[..3]), "{3 x.1 {3 x.2 x.3}}");
    }

    #[test]
    fn lets() {
        // One use: the value goes straight there. A leaf is written at every use.
        assert_eq!(emit_src("(def (main) Nat (let (x (+ 1 2)) x))").text, "@main = r1\n  #1u ~ $(.CA #2u r1)");
        assert_eq!(emit_src("(def (main) Nat (let (x 5) (+ x x)))").text, "@main = r1\n  #5u ~ $(.CA #5u r1)");
        // No uses: a value with wires is erased, and a leaf is dropped.
        assert_eq!(emit_src("(def (main) Nat (let (x (+ 1 2)) 7))").text, "@main = #7u\n  #1u ~ $(.CA #2u r1)\n  r1 ~ *");
        assert_eq!(emit_src("(def (main) Nat (let (x 5) 7))").text, "@main = #7u");
        // Several uses of a computed value: a tree of DUPs.
        assert_eq!(
            emit_src("(def (main) Nat (let (x (+ 1 2)) (+ x x)))").text,
            "@main = r4\n  #1u ~ $(.CA #2u r1)\n  r1 ~ {1 x.2 x.3}\n  x.3 ~ $(.CA x.2 r4)"
        );
        // Several uses of a static pair: copy the CON tree at each use (no DUP).
        assert_eq!(
            emit_src("(def (main) (Pair (Pair Nat Nat) (Pair Nat Nat)) (let (ω x (pair 1 2)) (pair x x)))").text,
            "@main = ((#1u #2u) (#1u #2u))"
        );
    }

    #[test]
    fn is_static_data_accepts_con_trees_of_leaves() {
        assert!(is_static_data("#3u"));
        assert!(is_static_data("*"));
        assert!(is_static_data("@f"));
        assert!(is_static_data("(#1u #2u)"));
        assert!(is_static_data("((#0u *) (#1u (#2u *)))"));
        assert!(is_static_data("<1 #3u <1 #4u #0u>>"));
        assert!(!is_static_data("<1 r1 #0u>"));
        assert!(!is_static_data("r1"));
        assert!(!is_static_data("(r1 #2u)"));
        assert!(!is_static_data("$(.AD #1u r)"));
        assert!(!is_static_data("{1 a b}"));
    }

    #[test]
    fn functions_and_pairs() {
        assert_eq!(emit_src("(def (main) (-> Nat Nat) (fn (x Nat) (+ x 1)))").text, "@main = (x.1 r2)\n  x.1 ~ $(.CA #1u r2)");
        assert_eq!(
            emit_src("(def (main) Nat (let ((a b) (pair 1 2)) a))").text,
            "@main = a.1\n  (#1u #2u) ~ (a.1 *)"
        );
        assert_eq!(
            emit_src("(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))").text,
            "@twice = ({1 f.1 f.2} (x.3 r5))\n  f.1 ~ (x.3 r4)\n  f.2 ~ (r4 r5)"
        );
    }

    /// Affine programs (every binder used at most once) match Lean `compileC`: no site `DUP`
    /// trees (`runtime-notes` §8, "Affine compileC ↔ emit").
    #[test]
    fn affine_programs_have_no_dup_sites() {
        let cases = [
            "(def (main) (-> Nat Nat) (fn (x Nat) x))",
            "(def (main) (-> Nat Nat) (fn (x Nat) (+ x 1)))",
            "(def (main) Nat ((fn (x Nat) x) 3))",
            "(def (main) Nat (let ((a b) (pair 1 2)) a))",
            "(def (main) Bool true)",
            "(def (main) Bool false)",
            "(def (main) Bool (if true false true))",
        ];
        for src in cases {
            let out = emit_src(src);
            assert!(
                out.sites.is_empty(),
                "affine program should have empty sites:\n{src}\n→ {:?}",
                out.sites
            );
            assert!(
                !out.text.contains('{'),
                "affine program should have no DUP trees in text:\n{src}\n→ {}",
                out.text
            );
        }
    }

    #[test]
    fn arrays_become_memory_ops() {
        assert_eq!(emit_src("(def (main) Nat (len (array 2)))").text, "@main = r2\n  #2u ~ $(.NW #0u r1)\n  r1 ~ $(.LN #0u r2)");
        assert_eq!(emit_src("(def (main) Stream (link 1 (link 2 (end))))").text, "@main = (#1u (#2u *))");
        assert_eq!(emit_src("(def (main) Stream (print 1 (print 2)))").text, "@main = (#1u (#2u *))");
        assert_eq!(
            emit_src("(def (main (in Stream)) Stream (link 0 in))").text,
            "@main = (in.1 (#0u in.1))"
        );
        assert_eq!(emit_src("(def (main) Nat (len (array 2 7)))").text, "@main = r2\n  #2u ~ $(.NW #7u r1)\n  r1 ~ $(.LN #0u r2)");
        assert_eq!(
            emit_src("(def (main) Nat (get (set (array 2 0) 1 4) 1))").text,
            "@main = r3\n  \
             #2u ~ $(.NW #0u r1)\n  \
             #1u ~ $(.ST #4u (r1 r2))\n  \
             r2 ~ $(.GT #1u r3)"
        );
    }
}
