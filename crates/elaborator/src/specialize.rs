//! Specialization, between checking and lowering: a copy of each template for each list of lengths
//! it is used at (`runtime-notes.md` §8, "Specialization").
//!
//! **A template** is a definition with implicit parameters whose values it needs while compiling:
//! it matches on a length, `(match n (1 e) … (m e))`, sorts a vector whose length depends on its
//! lengths, or calls a template at lengths that depend on them. Other definitions with implicit
//! parameters don't look at the lengths, so one copy serves every length, and the lengths are erased.
//!
//! For each list of lengths a template is used at, this stage makes a copy, such as `insert.len3`,
//! in which every length is a number: each match on a length is decided, each `(sort v)` knows its
//! length, and each call to a template names the copy it needs, which is made in turn. Copy names
//! contain `.`, which a source name can't, so they can't clash with the program's own. The type
//! checker has already written the lengths of every call and every `(sort v)` into the program,
//! in terms of the definition's own lengths, so a copy only has to put numbers in for them. This is
//! how C++ templates, Rust's const generics and Zig's `comptime` work.
//!
//! A template that calls itself must do so at a smaller total length, so that copying ends. Mutual
//! recursion that doesn't shrink is caught by a limit on the number of copies.

use std::collections::{HashMap, HashSet};

use crate::ast::{Def, Expr, ExprKind, Index, Term, Type};
use crate::sexp::{Error, Sexp, line_col};

// More copies than this means a template recursion that never ends.
const MAX_COPIES: usize = 10_000;

// The value of each length in scope: a copy's implicit parameters, and the m of each length match
// whose last arm has been chosen.
type Env = HashMap<String, u32>;

// Replaces every template by its copies. The other definitions keep their order, and the copies
// follow them.
pub fn specialize(src: &str, mut defs: Vec<Def>) -> Result<Vec<Def>, Error> {
    let templates = templates(&mut defs);
    let (originals, others): (Vec<Def>, Vec<Def>) = defs.into_iter().partition(|d| templates.contains(&d.name));
    let mut s = Specializer {
        src,
        templates: originals.into_iter().map(|d| (d.name.clone(), d)).collect(),
        made: HashSet::new(),
        queue: Vec::new(),
    };
    let mut out = Vec::new();
    for mut def in others {
        s.rewrite(&mut def.body, &Env::new(), None)?;
        out.push(def);
    }
    // Making a copy can ask for more copies, which join the queue.
    let mut next = 0;
    while next < s.queue.len() {
        let (name, lengths) = s.queue[next].clone();
        let copy = s.copy(&name, &lengths)?;
        out.push(copy);
        next += 1;
    }
    Ok(out)
}

// The names of the templates in defs. A definition is one if it matches on a length or sorts /
// top-ks a vector of unknown length, or if it calls a template at unknown lengths, which may make
// it one only after its callee is found to be one: so this repeats until nothing changes.
fn templates(defs: &mut [Def]) -> HashSet<String> {
    let mut found = HashSet::new();
    loop {
        let before = found.len();
        for def in defs.iter_mut() {
            if !def.implicits.is_empty() && !found.contains(&def.name) && needs_lengths(&mut def.body, &found) {
                found.insert(def.name.clone());
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

fn needs_lengths(e: &mut Expr, templates: &HashSet<String>) -> bool {
    lang::deep(|| {
        let unknown = |n: &Index| !n.terms.is_empty();
        let here = match &e.kind {
            ExprKind::MatchLength(..) => true,
            ExprKind::SortVec(_, length, _) | ExprKind::TopVec(_, _, length, _) => {
                length.as_ref().is_some_and(unknown)
            }
            ExprKind::Var(x, lengths) => templates.contains(x) && lengths.iter().any(unknown),
            _ => false,
        };
        here || e.kind.children_mut().into_iter().any(|child| needs_lengths(child, templates))
    })
}

struct Specializer<'a> {
    src: &'a str,
    templates: HashMap<String, Def>,
    made: HashSet<(String, Vec<u32>)>, // the copies asked for so far
    queue: Vec<(String, Vec<u32>)>,    // the copies to make, in the order they were asked for
}

// The name of the copy of template at these lengths: `insert.len3`, or `f.len2.len5`.
fn copy_name(template: &str, lengths: &[u32]) -> String {
    lengths.iter().fold(template.to_string(), |name, k| format!("{name}.len{k}"))
}

// The value of a length in a copy, where every length in scope has a value.
fn value(n: &Index, env: &Env) -> u32 {
    n.terms.iter().fold(n.constant, |sum, term| match term {
        Term::Var(x) => sum + env.get(x).copied().expect("the checker allows only lengths in scope"),
        Term::Meta(_) => unreachable!("the checker solves every metavariable"),
    })
}

// t with every length a number.
fn with_values(t: &Type, env: &Env) -> Type {
    match t {
        Type::Vec(n, a) => Type::Vec(Index::lit(value(n, env)), Box::new(with_values(a, env))),
        Type::Fun(a, b) => Type::Fun(Box::new(with_values(a, env)), Box::new(with_values(b, env))),
        Type::Pair(a, b) => Type::Pair(Box::new(with_values(a, env)), Box::new(with_values(b, env))),
        Type::Adt(name, args) => Type::Adt(name.clone(), args.iter().map(|a| with_values(a, env)).collect()),
        Type::Var(_) | Type::Meta(_) | Type::Nat | Type::W32 | Type::Bool | Type::Array | Type::String | Type::Stream | Type::Lines => t.clone(),
    }
}

impl Specializer<'_> {
    fn error<T>(&self, pos: usize, msg: impl std::fmt::Display) -> Result<T, Error> {
        let (line, col) = line_col(self.src, pos);
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    // The copy of a template at these lengths, with no implicit parameters left, and a marker
    // saying which template and lengths it came from.
    fn copy(&mut self, name: &str, lengths: &[u32]) -> Result<Def, Error> {
        let template = &self.templates[name];
        let env: Env = template.implicits.iter().cloned().zip(lengths.iter().copied()).collect();
        let mut copy = template.clone();
        copy.name = copy_name(name, lengths);
        copy.implicits.clear();
        copy.params = copy.params.iter().map(|(x, t)| (x.clone(), with_values(t, &env))).collect();
        copy.result = with_values(&copy.result, &env);
        let atom = |text: &str| Sexp::Atom(text.to_string(), copy.pos);
        let mark = [atom("specialization"), atom(name)].into_iter().chain(lengths.iter().map(|k| atom(&k.to_string())));
        copy.marks.push(Sexp::List(mark.collect(), copy.pos));
        self.rewrite(&mut copy.body, &env, Some((name, lengths.iter().sum())))?;
        Ok(copy)
    }

    // Puts numbers in for the lengths in e. `current` is the template being copied and its total
    // length, to check that it calls itself only at smaller lengths.
    fn rewrite(&mut self, e: &mut Expr, env: &Env, current: Option<(&str, u32)>) -> Result<(), Error> {
        lang::deep(|| self.rewrite_node(e, env, current))
    }

    fn rewrite_node(&mut self, e: &mut Expr, env: &Env, current: Option<(&str, u32)>) -> Result<(), Error> {
        match &mut e.kind {
            // Keep only the arm for n's value. In the last arm, m is n minus the other arms.
            ExprKind::MatchLength(n, arms, m, _) => {
                let k = value(&Index::term(Term::Var(n.clone())), env) as usize;
                if k <= arms.len() {
                    e.replace_with(|e| match e.kind {
                        ExprKind::MatchLength(_, mut arms, ..) => arms.swap_remove(k - 1),
                        _ => unreachable!(),
                    });
                    return self.rewrite(e, env, current);
                }
                let mut inner = env.clone();
                inner.insert(m.clone(), (k - arms.len()) as u32);
                e.replace_with(|e| match e.kind {
                    ExprKind::MatchLength(.., default) => *default,
                    _ => unreachable!(),
                });
                return self.rewrite(e, &inner, current);
            }
            ExprKind::Var(x, lengths) if self.templates.contains_key(x.as_str()) => {
                let ks: Vec<u32> = lengths.iter().map(|n| value(n, env)).collect();
                if let Some((name, total)) = current
                    && name == x
                    && ks.iter().sum::<u32>() >= total
                {
                    let msg = format!("`{x}` calls itself at lengths {ks:?}, which are not smaller, so its copies would never end");
                    return self.error(e.pos, msg);
                }
                let key = (x.clone(), ks.clone());
                if self.made.insert(key.clone()) {
                    if self.made.len() > MAX_COPIES {
                        return self.error(e.pos, format!("more than {MAX_COPIES} copies of templates: `{x}` may recurse without shrinking"));
                    }
                    self.queue.push(key);
                }
                *x = copy_name(x, &ks);
                lengths.clear();
            }
            ExprKind::SortVec(_, length, _) => {
                let n = value(length.as_ref().expect("the checker records every sort's length"), env);
                *length = Some(Index::lit(n));
            }
            ExprKind::TopVec(_, _, length, _) => {
                let n = value(length.as_ref().expect("the checker records every top's length"), env);
                *length = Some(Index::lit(n));
            }
            _ => {}
        }
        for child in e.kind.children_mut() {
            self.rewrite(child, env, current)?;
        }
        Ok(())
    }
}
