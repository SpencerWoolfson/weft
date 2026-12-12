//! Data types in the compile stage: how a value of an `enum` is laid out in the net, and how a
//! match on one finds its fields (`work/direction.md` §7).
//!
//! The checker handles data types in full: declarations, constructors and `MatchAdt` stay in
//! `lang`, and the type description stays there too, for `host::show`. This module is the one
//! place in the compiler that reads a [`DataDecl`]. Lowering asks it three things:
//! - **Which constructor is this name?** [`Datas::ctor`].
//! - **What does a use of a constructor build?** [`construct`]: the value for a full application,
//!   `λ`s for a partial or bare one, and an application of the value to any arguments left over.
//! - **How does a match arm receive its fields?** [`Datas::arms_by_tag`] puts the arms in tag
//!   order, the order of the exact table's branches, and [`arm_fields`] gives each arm's pattern.
//!
//! **The layout** (proposals/done/constructor-labels.md §3.4). A constructor's tag is its index in
//! its declaration. A constructor without fields is its tag, a `Nat`. A constructor with fields is
//! one node, `LExpr::Ctor(tag, first, rest)`, emitted `<tag a b>`, where `rest` is `*` for one
//! field, the second field for two, and a pair chain for more. A later choice of layout, such as a
//! struct as a plain `CON`, belongs here.
//!
//! **Other crates use the layout through [`Shape`]** (`work/file-input.md` §6, item 2): [`build`]
//! lays fields out and [`split`] takes them back apart. Both are generic over what a field is, so
//! lowering builds from `LExpr`s, `host::show` reads ports from a finished net, and file input will
//! build ports. None of them repeats the rules above.

use lang::{AdtArm, DataDecl};

use crate::lower::{LExpr, Param};

/// One constructor, as lowering needs it: its tag and how many fields it has.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CtorInfo {
    pub tag: u32,
    pub arity: usize,
}

/// The module's data declarations.
pub struct Datas {
    decls: Vec<DataDecl>,
}

impl Datas {
    pub fn new(decls: Vec<DataDecl>) -> Datas {
        Datas { decls }
    }

    /// The constructor called `name`, if there is one.
    pub fn ctor(&self, name: &str) -> Option<CtorInfo> {
        self.decls.iter().find_map(|data| {
            let tag = data.ctors.iter().position(|c| c.name == name)?;
            Some(CtorInfo { tag: tag as u32, arity: data.ctors[tag].fields.len() })
        })
    }

    /// A match's arms in tag order, with each arm's constructor. The checker has made the match
    /// exhaustive, with one arm per constructor of one data type.
    pub fn arms_by_tag<'e>(&self, arms: &'e [AdtArm]) -> Vec<(CtorInfo, &'e AdtArm)> {
        let data = self
            .decls
            .iter()
            .find(|d| d.ctors.iter().any(|c| c.name == arms[0].ctor))
            .expect("checker ensures constructors");
        data.ctors
            .iter()
            .enumerate()
            .map(|(tag, ctor)| {
                let arm = arms.iter().find(|a| a.ctor == ctor.name).expect("exhaustive");
                debug_assert_eq!(arm.binders.len(), ctor.fields.len(), "an arm binds every field");
                (CtorInfo { tag: tag as u32, arity: ctor.fields.len() }, arm)
            })
            .collect()
    }
}

/// A use of constructor `name` applied to `args`, which may be fewer or more than its fields.
/// - As many as its fields: the constructor's value ([`ctor_value`]).
/// - Fewer, or none: `λ`s over the missing fields, named `name.a0`, `name.a1`, …, around the value.
/// - More: the value applied to the rest, which only type checks when the value is a function.
pub fn construct(name: &str, ctor: CtorInfo, mut args: Vec<LExpr>) -> LExpr {
    if args.len() >= ctor.arity {
        let rest = args.split_off(ctor.arity);
        let value = ctor_value(ctor.tag, args);
        return rest.into_iter().fold(value, |f, a| LExpr::App(Box::new(f), Box::new(a)));
    }
    let missing: Vec<String> = (0..ctor.arity - args.len()).map(|i| format!("{name}.a{i}")).collect();
    args.extend(missing.iter().map(|x| LExpr::Var(x.clone())));
    let value = ctor_value(ctor.tag, args);
    missing.into_iter().rev().fold(value, |body, x| LExpr::Fn(x, Box::new(body)))
}

/// A constructor value: its tag alone when it has no fields, otherwise a constructor node holding
/// the first field and the rest.
fn ctor_value(tag: u32, fields: Vec<LExpr>) -> LExpr {
    let pair = |a, b| LExpr::Pair(Box::new(a), Box::new(b));
    match build(tag, fields, pair, || LExpr::End) {
        Shape::Tag(tag) => LExpr::Nat(tag),
        Shape::Node(tag, first, rest) => LExpr::Ctor(tag, Box::new(first), Box::new(rest)),
    }
}

/// How a constructor's value sits in the net, with parts of any type `T`.
#[derive(Debug, PartialEq)]
pub enum Shape<T> {
    /// No fields: the tag alone, a `Nat`.
    Tag(u32),
    /// A constructor node labelled with the tag, and what its two slots hold.
    Node(u32, T, T),
}

/// The value of constructor `tag` with these fields. `pair` joins two parts into a pair node, and
/// `end` makes the `*` that fills a one-field node's second slot. `pair` is `FnMut`, so a caller
/// that writes nodes into a buffer can do so from inside it (`host::decode`).
pub fn build<T>(tag: u32, fields: Vec<T>, mut pair: impl FnMut(T, T) -> T, end: impl FnOnce() -> T) -> Shape<T> {
    let mut fields = fields.into_iter();
    let Some(first) = fields.next() else {
        return Shape::Tag(tag);
    };
    // The rest as a right-nested pair chain: `b`, or `(b c)`, or `(b (c d))`, …
    let mut rest = fields.rev();
    let rest = match rest.next() {
        None => end(),
        Some(last) => rest.fold(last, |chain, field| pair(field, chain)),
    };
    Shape::Node(tag, first, rest)
}

/// The `arity` fields of a constructor node whose slots hold `first` and `rest`: the inverse of
/// [`build`]. `unpair` opens one pair of the chain, and `None` from it means the net doesn't have
/// the shape (the caller decides what that means). With one field, `rest` is the unused `*`.
pub fn split<T>(arity: usize, first: T, rest: T, mut unpair: impl FnMut(T) -> Option<(T, T)>) -> Option<Vec<T>> {
    let mut fields = Vec::with_capacity(arity);
    fields.push(first);
    if arity >= 2 {
        // Walked by count, not by type: in `C(Nat, (Nat, Nat))` the last field is itself a pair.
        let mut chain = rest;
        for _ in 2..arity {
            let (field, more) = unpair(chain)?;
            fields.push(field);
            chain = more;
        }
        fields.push(chain);
    }
    Some(fields)
}

/// The pattern an arm binds its fields with, as [`build`] lays them out, or `None` for a
/// constructor without fields. One field is `(x *)`: the node's second slot holds `*`, which the
/// arm names `prefix.none` and never uses.
pub fn arm_fields(ctor: CtorInfo, binders: &[String], prefix: &str) -> Option<Param> {
    match (ctor.arity, binders) {
        (0, _) => None,
        (1, [x]) => Some(Param::Tuple(vec![x.clone(), format!("{prefix}.none")])),
        _ => Some(Param::Tuple(binders.to_vec())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Fields as strings, pairs written `(a b)`, so a layout reads the way `.ic` text does.
    fn layout(fields: &[&str]) -> Shape<String> {
        let fields = fields.iter().map(|f| f.to_string()).collect();
        build(7, fields, |a, b| format!("({a} {b})"), || "*".to_string())
    }

    #[test]
    fn build_lays_fields_out_as_the_node_expects() {
        assert_eq!(layout(&[]), Shape::Tag(7));
        assert_eq!(layout(&["a"]), Shape::Node(7, "a".into(), "*".into()));
        assert_eq!(layout(&["a", "b"]), Shape::Node(7, "a".into(), "b".into()));
        assert_eq!(layout(&["a", "b", "c", "d"]), Shape::Node(7, "a".into(), "(b (c d))".into()));
    }

    // `split` undoes `build` for every arity, on a tree that can be opened.
    #[test]
    fn split_inverts_build() {
        #[derive(Clone, Debug, PartialEq)]
        enum Tree {
            Leaf(usize),
            End,
            Pair(Box<Tree>, Box<Tree>),
        }
        let unpair = |t: Tree| match t {
            Tree::Pair(a, b) => Some((*a, *b)),
            _ => None,
        };
        for arity in 1..6 {
            let fields: Vec<Tree> = (0..arity).map(Tree::Leaf).collect();
            let pair = |a, b| Tree::Pair(Box::new(a), Box::new(b));
            let Shape::Node(_, first, rest) = build(0, fields.clone(), pair, || Tree::End) else {
                panic!("{arity} fields make a node");
            };
            assert_eq!(split(arity, first, rest, unpair), Some(fields));
        }
    }
}
