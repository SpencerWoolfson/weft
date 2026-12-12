//! How much an expression uses a variable, as a quantity (`work/quantities.md` §2).
//!
//! Generic over the semiring: subterms that both run add (`+`), branches join (`∨`), and a
//! variable is `ONE`. Nothing is scaled by a parameter's quantity. A copyable value is shared, not
//! recomputed, so passing `(len xs)` to a parameter used many times still uses `xs` once; and a
//! closure, the one kind of value whose copying would copy its captured variables, is never
//! copied (§3). `check::check` rejects a binder used more than its quantity allows, and a quantity
//! that allows copying on a type that isn't [`copyable`] (step 3 of `work/quantities.md` §7).

use std::collections::HashMap;

use lang::{Affine, Expr, ExprKind, Module, Pattern, Quantity, Type};

/// Whether a `DUP` may copy values of type `t`: whether none of its values can hold a closure or a
/// console stream (`work/quantities.md` §3). A function type is not copyable here: its values may be
/// closures. The checker allows ω on a binder whose own type is a function only where it can see
/// that every value it receives is a function pointer (`check::Source`); inside a pair, a vector or a
/// data type it can't, so there ω is rejected. A data type is copyable when every field of every constructor is;
/// `seen` stops the recursion through recursive data types, which are copyable unless some other
/// field says otherwise.
pub fn copyable(t: &Type, module: &Module) -> bool {
    copyable_in(t, module, &mut Vec::new())
}

// How deep data types may nest inside each other before `copyable` gives up and says no. Only a
// type whose arguments grow as it nests, such as `(data (Nest A) (Leaf A) (Deeper (Nest (Pair A A))))`,
// gets this deep.
const MAX_NESTING: usize = 64;

// `seen` holds the data types being looked inside, with their arguments: `(List Nat)` met again
// inside `(List Nat)` is assumed copyable, as its other fields decide. Whole types, not names:
// `(Wrap (Wrap Stream))` is not copyable even though `Wrap` is met inside `Wrap`.
fn copyable_in(t: &Type, module: &Module, seen: &mut Vec<Type>) -> bool {
    match t {
        Type::Nat | Type::W32 | Type::Bool | Type::Array | Type::String => true,
        Type::Stream | Type::Lines | Type::Fun(..) => false,
        Type::Pair(a, b) => copyable_in(a, module, seen) && copyable_in(b, module, seen),
        Type::Vec(_, a) => copyable_in(a, module, seen),
        // Copyable when every field is, with the type arguments put in for the parameters.
        Type::Adt(name, args) => match module.data(name) {
            None => false,
            Some(data) => {
                if seen.contains(t) {
                    return true;
                }
                if seen.len() >= MAX_NESTING {
                    return false;
                }
                seen.push(t.clone());
                let all = data.ctors.iter().all(|c| c.fields.iter().all(|f| copyable_in(&f.subst(&data.params, args), module, seen)));
                seen.pop();
                all
            }
        },
        // A type parameter could be anything, including a type that can't be copied, as a
        // generic `T` without `Copy` in Rust. An unknown type is treated the same way.
        Type::Var(_) | Type::Meta(_) => false,
    }
}

/// The quantity a binder of type `t` gets when none is written (`work/quantities.md` §3).
/// Numbers and Booleans, and pairs and vectors made only of them, are ω, like Rust's `Copy`
/// types. Everything else is 1: data types, arrays, strings and console streams, and functions,
/// which today can't be told apart from closures.
pub fn default_quantity(t: &Type) -> Affine {
    match t {
        Type::Nat | Type::W32 | Type::Bool => Affine::Many,
        Type::Pair(a, b) => default_quantity(a).min(default_quantity(b)),
        Type::Vec(_, a) => default_quantity(a),
        Type::Array | Type::String | Type::Stream | Type::Lines | Type::Fun(..) | Type::Adt(..) | Type::Var(_) | Type::Meta(_) => {
            Affine::One
        }
    }
}

/// How much `e` uses the variable `x`, not counting uses under a binder that shadows it.
pub fn uses<Q: Quantity>(x: &str, e: &Expr) -> Q {
    lang::deep(|| uses_node(x, e))
}

fn uses_node<Q: Quantity>(x: &str, e: &Expr) -> Q {
    let all = |es: &[&Expr]| es.iter().fold(Q::ZERO, |q, e| q.add(uses(x, e)));
    // A body under binders: nothing, if one of them is x.
    let under = |binders: &[&str], body: &Expr| if binders.contains(&x) { Q::ZERO } else { uses(x, body) };
    match &e.kind {
        ExprKind::Var(y, _) => if y == x { Q::ONE } else { Q::ZERO },
        ExprKind::Nat(_) | ExprKind::W32(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::End => Q::ZERO,
        ExprKind::Cat(a, b)
        | ExprKind::App(a, b)
        | ExprKind::Pair(a, b)
        | ExprKind::Op(_, a, b)
        | ExprKind::Link(a, b)
        | ExprKind::Print(a, b)
        | ExprKind::PrintLn(a, b) => all(&[a, b]),
        ExprKind::Read(a) | ExprKind::ReadLn(a) | ExprKind::Mark(_, a) => uses(x, a),
        ExprKind::SortVec(v, ..) | ExprKind::TopVec(_, v, ..) => uses(x, v),
        ExprKind::Array(_, args) | ExprKind::Vec(args) => args.iter().fold(Q::ZERO, |q, a| q.add(uses(x, a))),
        ExprKind::Fn(_, y, _, body) => under(&[y], body),
        ExprKind::Let(_, Pattern::Name(y), value, body) => uses::<Q>(x, value).add(under(&[y], body)),
        ExprKind::Let(_, Pattern::Pair(y, z), value, body) => uses::<Q>(x, value).add(under(&[y, z], body)),
        ExprKind::If(c, then, otherwise) => uses::<Q>(x, c).add(uses::<Q>(x, then).join(uses(x, otherwise))),
        ExprKind::Match(scrutinee, arms, n, default) => {
            let arms = arms.iter().fold(under(&[n], default), |q, arm| q.join(uses(x, arm)));
            uses::<Q>(x, scrutinee).add(arms)
        }
        ExprKind::MatchAdt(scrutinee, arms) => {
            let arms = arms.iter().fold(Q::ZERO, |q, arm| {
                let binders: Vec<&str> = arm.binders.iter().map(String::as_str).collect();
                q.join(under(&binders, &arm.body))
            });
            uses::<Q>(x, scrutinee).add(arms)
        }
        // A match on a length binds a length, never a value, so it can't shadow x.
        ExprKind::MatchLength(_, arms, _, default) => arms.iter().fold(uses(x, default), |q, arm| q.join(uses(x, arm))),
    }
}

/// How much each binder's scope uses it, for many binders at once: `binders` lists each name with
/// its scope, and the answer comes back in the same order. One walk of `roots` finds them all,
/// where asking [`uses`] for each binder walked its whole scope again, which is quadratic in a chain
/// of `let`s such as a large `sort` expands to (`work/pipeline-audit.md` §6). A scope that isn't
/// under any of `roots` is counted on its own with [`uses`].
pub fn uses_of_binders<'e, Q: Quantity>(roots: &[&'e Expr], binders: &[(&str, &'e Expr)]) -> Vec<Q> {
    // Each scope is found by its address: a raw pointer used only as a name, never followed. It
    // stays valid because the expressions are borrowed, unchanged, for this whole call.
    let mut wanted: HashMap<*const Expr, Vec<usize>> = HashMap::new();
    for (i, (_, scope)) in binders.iter().enumerate() {
        wanted.entry(*scope as *const Expr).or_default().push(i);
    }
    let mut walk = Walk { binders, wanted, found: vec![None; binders.len()] };
    for root in roots {
        walk.free(root);
    }
    let found = walk.found;
    binders.iter().zip(found).map(|(&(x, scope), q)| q.unwrap_or_else(|| uses(x, scope))).collect()
}

// A subexpression's free variables, with how much it uses each.
type Free<'e, Q> = HashMap<&'e str, Q>;

struct Walk<'b, 'e, Q> {
    binders: &'b [(&'b str, &'e Expr)],
    wanted: HashMap<*const Expr, Vec<usize>>, // scope address → indices into `binders`
    found: Vec<Option<Q>>,
}

impl<'e, Q: Quantity> Walk<'_, 'e, Q> {
    fn free(&mut self, e: &'e Expr) -> Free<'e, Q> {
        let free = lang::deep(|| self.free_node(e));
        if let Some(indices) = self.wanted.get(&(e as *const Expr)) {
            for &i in indices {
                self.found[i] = Some(free.get(self.binders[i].0).copied().unwrap_or(Q::ZERO));
            }
        }
        free
    }

    // The same cases as `uses_node`, for every variable at once.
    fn free_node(&mut self, e: &'e Expr) -> Free<'e, Q> {
        match &e.kind {
            ExprKind::Var(y, _) => HashMap::from([(y.as_str(), Q::ONE)]),
            ExprKind::Nat(_) | ExprKind::W32(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::End => HashMap::new(),
            ExprKind::Cat(a, b)
            | ExprKind::App(a, b)
            | ExprKind::Pair(a, b)
            | ExprKind::Op(_, a, b)
            | ExprKind::Link(a, b)
            | ExprKind::Print(a, b)
            | ExprKind::PrintLn(a, b) => {
                let a = self.free(a);
                let b = self.free(b);
                merge(a, b, Q::add)
            }
            ExprKind::Read(a) | ExprKind::ReadLn(a) | ExprKind::Mark(_, a) => self.free(a),
            ExprKind::SortVec(v, ..) | ExprKind::TopVec(_, v, ..) => self.free(v),
            ExprKind::Array(_, args) | ExprKind::Vec(args) => {
                let mut free = HashMap::new();
                for a in args {
                    let more = self.free(a);
                    free = merge(free, more, Q::add);
                }
                free
            }
            ExprKind::Fn(_, y, _, body) => self.under(&[y], body),
            ExprKind::Let(_, Pattern::Name(y), value, body) => {
                let value = self.free(value);
                let body = self.under(&[y], body);
                merge(value, body, Q::add)
            }
            ExprKind::Let(_, Pattern::Pair(y, z), value, body) => {
                let value = self.free(value);
                let body = self.under(&[y, z], body);
                merge(value, body, Q::add)
            }
            ExprKind::If(c, then, otherwise) => {
                let c = self.free(c);
                let then = self.free(then);
                let otherwise = self.free(otherwise);
                merge(c, merge(then, otherwise, Q::join), Q::add)
            }
            ExprKind::Match(scrutinee, arms, n, default) => {
                let mut branches = self.under(&[n], default);
                for arm in arms {
                    let arm = self.free(arm);
                    branches = merge(branches, arm, Q::join);
                }
                let scrutinee = self.free(scrutinee);
                merge(scrutinee, branches, Q::add)
            }
            ExprKind::MatchAdt(scrutinee, arms) => {
                let mut branches = HashMap::new();
                for arm in arms {
                    let binders: Vec<&str> = arm.binders.iter().map(String::as_str).collect();
                    let arm = self.under(&binders, &arm.body);
                    branches = merge(branches, arm, Q::join);
                }
                let scrutinee = self.free(scrutinee);
                merge(scrutinee, branches, Q::add)
            }
            ExprKind::MatchLength(_, arms, _, default) => {
                let mut branches = self.free(default);
                for arm in arms {
                    let arm = self.free(arm);
                    branches = merge(branches, arm, Q::join);
                }
                branches
            }
        }
    }

    // The free variables of `body` once `binders` are bound around it.
    fn under(&mut self, binders: &[&str], body: &'e Expr) -> Free<'e, Q> {
        let mut free = self.free(body);
        for x in binders {
            free.remove(*x); // look up as `str`, so the binder names needn't live as long as the tree
        }
        free
    }
}

// Two maps combined name by name with `op`, which is `add` for subterms that both run and `join`
// for branches. A name missing on one side counts as `ZERO` there, and `ZERO` is the identity of
// both (`q + 0 = q`, and `q ∨ 0 = q` because `ZERO` is the bottom), so only the names on the
// smaller side need work. Both operations commute, so it doesn't matter which side is smaller,
// and merging the smaller map into the larger keeps a long chain of `let`s linear.
fn merge<'e, Q: Quantity>(a: Free<'e, Q>, b: Free<'e, Q>, op: fn(Q, Q) -> Q) -> Free<'e, Q> {
    let (mut big, small) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    for (x, q) in small {
        let e = big.entry(x).or_insert(Q::ZERO);
        *e = op(*e, q);
    }
    big
}

/// Where `e` uses the variable `x`: the position of every occurrence, in source order, not counting
/// those under a binder that shadows it. Every arm of a branch is included, so the list can be
/// longer than the uses that run; it is for error messages, after [`uses`] has found too many.
pub fn use_positions(x: &str, e: &Expr) -> Vec<usize> {
    let mut out = Vec::new();
    collect_uses(x, e, &mut out);
    out.sort_unstable();
    out
}

fn collect_uses(x: &str, e: &Expr, out: &mut Vec<usize>) {
    lang::deep(|| collect_uses_node(x, e, out))
}

fn collect_uses_node(x: &str, e: &Expr, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Var(y, _) => {
            if y == x {
                out.push(e.pos)
            }
        }
        ExprKind::Nat(_) | ExprKind::W32(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::End => {}
        ExprKind::Cat(a, b)
        | ExprKind::App(a, b)
        | ExprKind::Pair(a, b)
        | ExprKind::Op(_, a, b)
        | ExprKind::Link(a, b)
        | ExprKind::Print(a, b)
        | ExprKind::PrintLn(a, b) => {
            collect_uses(x, a, out);
            collect_uses(x, b, out);
        }
        ExprKind::Read(a) | ExprKind::ReadLn(a) | ExprKind::Mark(_, a) => collect_uses(x, a, out),
        ExprKind::SortVec(v, ..) | ExprKind::TopVec(_, v, ..) => collect_uses(x, v, out),
        ExprKind::Array(_, args) | ExprKind::Vec(args) => args.iter().for_each(|a| collect_uses(x, a, out)),
        ExprKind::Fn(_, y, _, body) => {
            if y != x {
                collect_uses(x, body, out)
            }
        }
        ExprKind::Let(_, Pattern::Name(y), value, body) => {
            collect_uses(x, value, out);
            if y != x {
                collect_uses(x, body, out)
            }
        }
        ExprKind::Let(_, Pattern::Pair(y, z), value, body) => {
            collect_uses(x, value, out);
            if y != x && z != x {
                collect_uses(x, body, out)
            }
        }
        ExprKind::If(c, then, otherwise) => {
            collect_uses(x, c, out);
            collect_uses(x, then, out);
            collect_uses(x, otherwise, out);
        }
        ExprKind::Match(scrutinee, arms, n, default) => {
            collect_uses(x, scrutinee, out);
            arms.iter().for_each(|a| collect_uses(x, a, out));
            if n != x {
                collect_uses(x, default, out)
            }
        }
        ExprKind::MatchAdt(scrutinee, arms) => {
            collect_uses(x, scrutinee, out);
            for arm in arms {
                if !arm.binders.iter().any(|b| b == x) {
                    collect_uses(x, &arm.body, out)
                }
            }
        }
        ExprKind::MatchLength(_, arms, _, default) => {
            arms.iter().for_each(|a| collect_uses(x, a, out));
            collect_uses(x, default, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::parse;
    use lang::Affine;

    // Uses of `x` in the body of `(def (f (x Nat) (y Nat)) Nat body)`.
    fn uses_in(body: &str) -> Affine {
        let src = format!("(def (f (x Nat) (y Nat)) Nat {body})");
        let module = parse(&src).unwrap();
        uses("x", &module.defs[0].body)
    }

    #[test]
    fn sequences_add_and_branches_join() {
        assert_eq!(uses_in("y"), Affine::Zero);
        assert_eq!(uses_in("x"), Affine::One);
        assert_eq!(uses_in("(+ x y)"), Affine::One);
        assert_eq!(uses_in("(+ x x)"), Affine::Many);
        assert_eq!(uses_in("(if (== y 0) x x)"), Affine::One);
        assert_eq!(uses_in("(if (== x 0) x y)"), Affine::Many);
        assert_eq!(uses_in("(match y (0 x) (n (+ n x)))"), Affine::One);
    }

    // `uses_of_binders` gives the same answers as `uses`, one binder at a time.
    #[test]
    fn one_walk_agrees_with_one_binder_at_a_time() {
        for body in [
            "y",
            "(+ x x)",
            "(if (== x 0) x y)",
            "(match y (0 x) (n (+ n x)))",
            "(let (z x) (let (x z) (+ x x)))",
            "(let (a (+ x y)) (let (b (+ a a)) (if (== b 0) (+ a x) y)))",
            "(match y (0 1) (x (+ x x)))",
        ] {
            let src = format!("(def (f (x Nat) (y Nat)) Nat {body})");
            let module = parse(&src).unwrap();
            let root = &module.defs[0].body;
            // Every binder of this body: x and y over the whole body, plus each `let`'s name over
            // its body.
            let mut binders = vec![("x", root), ("y", root)];
            let mut e = root;
            while let ExprKind::Let(_, Pattern::Name(n), _, rest) = &e.kind {
                binders.push((n.as_str(), &**rest));
                e = rest;
            }
            let one_walk: Vec<Affine> = uses_of_binders(&[root], &binders);
            let each: Vec<Affine> = binders.iter().map(|&(x, scope)| uses(x, scope)).collect();
            assert_eq!(one_walk, each, "{body}");
        }
    }

    #[test]
    fn shadowing_stops_the_count() {
        assert_eq!(uses_in("(let (x 1) (+ x x))"), Affine::Zero);
        assert_eq!(uses_in("(let (z x) (let (x z) (+ x x)))"), Affine::One);
        assert_eq!(uses_in("(match y (0 1) (x (+ x x)))"), Affine::Zero);
    }
}
