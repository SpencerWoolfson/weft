//! Prints a result the way Weft writes it: `1335`, `[1, 2, 5]`, `(7, true)`, `Cons(1, Nil)`.
//!
//! The runtime's readback (`Program::readback`) sees only the net, so it prints what the net holds:
//! `#1335u`, nested pairs, constructor tag numbers, array handles. The net alone can't say whether
//! a pair is a tuple, two elements of a vector or a constructor's fields. `main`'s result type can,
//! so this walks the net and the type together.

use std::fmt::Write as _;

use compiler::data;
use lang::{DataDecl, Type};
use net::syntax::View;
use runtime::net::{Agent, Kind, Port, Side, Slot, Tag, Value, ctor_tag, label};

/// `root` printed as a value of type `ty`, or `None` when the net doesn't have the shape the type
/// says; the caller then falls back to the raw readback. `follow` takes a port to what its wire
/// leads to, as in `console::output`.
pub fn show<V: View>(
    view: &V,
    follow: impl Fn(Port) -> Port,
    datas: &[DataDecl],
    ty: &Type,
    root: Port,
) -> Option<String> {
    let printer = Printer { view, follow, datas };
    let mut out = String::new();
    printer.value(ty, root, &mut out)?;
    Some(out)
}

struct Printer<'a, V, F> {
    view: &'a V,
    follow: F,
    datas: &'a [DataDecl],
}

impl<V: View, F: Fn(Port) -> Port> Printer<'_, V, F> {
    // What one of a node's aux ports leads to.
    fn child(&self, p: Port, side: Side) -> Port {
        (self.follow)(self.view.get(Slot::new(p.addr(), side)))
    }

    // `p` as a value of `kind`, if it is one.
    fn val(&self, p: Port, kind: Kind) -> Option<Value> {
        (p.tag() == Tag::Val && p.value().kind == kind).then(|| p.value())
    }

    // A pair node: a tuple, two vector elements or a constructor's payload.
    fn pair(&self, p: Port) -> Option<(Port, Port)> {
        (p.agent() == Agent::Con).then(|| (self.child(p, Side::L), self.child(p, Side::R)))
    }

    // Recursive once per nested value, so it grows the stack through `deep`, like every pass.
    fn value(&self, ty: &Type, p: Port, out: &mut String) -> Option<()> {
        elaborator::sexp::deep(|| self.value_node(ty, (self.follow)(p), out))
    }

    fn value_node(&self, ty: &Type, p: Port, out: &mut String) -> Option<()> {
        match ty {
            Type::Nat => write!(out, "{}", self.val(p, Kind::U32)?.bits).ok(),
            Type::W32 => write!(out, "{}w", self.val(p, Kind::I32)?.bits).ok(),
            Type::Bool => write!(out, "{}", self.val(p, Kind::Bool)?.bits != 0).ok(),
            Type::String => {
                let h = self.val(p, Kind::String)?;
                // `{:?}` quotes the text and escapes quotes and control characters, as Weft's
                // string literals do.
                write!(out, "{:?}", self.view.utf8(h.bits)?).ok()
            }
            Type::Array => {
                let h = self.val(p, Kind::Handle)?;
                let items = self.view.array(h.bits)?;
                let items: Vec<String> = items.iter().map(u32::to_string).collect();
                write!(out, "[{}]", items.join(", ")).ok()
            }
            Type::Fun(..) => {
                out.push_str("<function>");
                Some(())
            }
            Type::Pair(..) => {
                out.push('(');
                self.tuple(ty, p, out)?;
                out.push(')');
                Some(())
            }
            Type::Vec(n, elem) => self.vector(n.as_lit()?, elem, p, out),
            Type::Adt(name, args) => self.adt(name, args, p, out),
            _ => None, // a type variable: `main`'s result is always concrete
        }
    }

    // `(A, B, C)` is `(A, (B, C))`, so a tuple's last component may be a pair itself: print its
    // parts in the same parentheses, the way the program writes the tuple.
    fn tuple(&self, ty: &Type, p: Port, out: &mut String) -> Option<()> {
        let mut ty = ty;
        let mut p = p;
        while let Type::Pair(a, b) = ty {
            let (l, r) = self.pair(p)?;
            self.value(a, l, out)?;
            out.push_str(", ");
            ty = b;
            p = r;
        }
        self.value(ty, p, out)
    }

    // A vector of n is n - 1 pairs, the last holding the last two elements: `(a (b c))`.
    fn vector(&self, n: u32, elem: &Type, p: Port, out: &mut String) -> Option<()> {
        out.push('[');
        let mut p = p;
        for _ in 1..n {
            let (l, r) = self.pair(p)?;
            self.value(elem, l, out)?;
            out.push_str(", ");
            p = (self.follow)(r);
        }
        self.value(elem, p, out)?;
        out.push(']');
        Some(())
    }

    // A constructor without fields is its tag, a `U32`; one with fields is a constructor node
    // labelled with its tag. `compiler::data` owns the layout, and `split` finds the fields.
    fn adt(&self, name: &str, args: &[Type], p: Port, out: &mut String) -> Option<()> {
        let data = self.datas.iter().find(|d| d.name == name)?;
        let (tag, payload) = match p.agent() {
            Agent::Ctor => (ctor_tag(label(p.ext())), Some((self.child(p, Side::L), self.child(p, Side::R)))),
            _ => (self.val(p, Kind::U32)?.bits, None),
        };
        let ctor = data.ctors.get(tag as usize)?;
        // A struct prints as a program builds one, `Person { name: "ada", age: 36 }`, not by its
        // constructor's core name, `Person.mk`.
        let is_struct = data.is_struct();
        out.push_str(if is_struct { &data.name } else { &ctor.name });
        let types: Vec<Type> = ctor.fields.iter().map(|f| f.subst(&data.params, args)).collect();
        let Some((first, rest)) = payload else {
            return types.is_empty().then_some(());
        };
        if types.is_empty() {
            return None; // a node for a constructor without fields
        }
        let fields = data::split(types.len(), first, rest, |p| self.pair((self.follow)(p)))?;
        out.push_str(if is_struct { " { " } else { "(" });
        for (i, (ty, field)) in types.iter().zip(fields).enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            if is_struct {
                out.push_str(&ctor.field_names[i]);
                out.push_str(": ");
            }
            self.value(ty, field, out)?;
        }
        out.push_str(if is_struct { " }" } else { ")" });
        Some(())
    }
}
