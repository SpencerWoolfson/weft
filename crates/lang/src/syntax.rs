//! Which syntax a program was written in, so that messages show types, quantities and code the
//! way the program writes them (work/surface-syntax.md §10.4, step 5b): `(Vec 3 Nat)` and `ω` for
//! the core's S-expressions, `Vec<Nat, 3>` and `shared` for the surface syntax.

use std::fmt;

use crate::ast::{Index, Term, Type};
use crate::quantity::Affine;

/// The syntax of a program's source text.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Syntax {
    /// S-expressions, the core (`.sexpr`).
    #[default]
    Core,
    /// The surface syntax (`.wf`).
    Surface,
}

impl Syntax {
    /// `.wf` is the surface syntax; anything else is S-expressions, as `desugar::from_path_src`
    /// decides.
    pub fn of_path(path: &str) -> Self {
        if path.ends_with(".wf") { Syntax::Surface } else { Syntax::Core }
    }

    /// A quantity as this syntax writes it: `ω` or `` `shared` ``.
    pub fn quantity(self, q: Affine) -> String {
        match self {
            Syntax::Core => q.to_string(),
            Syntax::Surface => match q {
                Affine::Zero => "`erased`",
                Affine::One => "`once`",
                Affine::Many => "`shared`",
            }
            .to_string(),
        }
    }
}

/// A type, printed in a given syntax. Made by [`Type::show`].
pub struct Shown<'a>(&'a Type, Syntax);

impl Type {
    /// This type in `syntax`: `(Vec (+ n 1) Nat)` in the core, `Vec<Nat, n + 1>` on the surface.
    pub fn show(&self, syntax: Syntax) -> Shown<'_> {
        Shown(self, syntax)
    }
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.1 {
            Syntax::Core => write!(f, "{}", self.0),
            Syntax::Surface => surface(self.0, false, f),
        }
    }
}

// `left_of_arrow` puts an arrow in parentheses: `(A -> B) -> C`.
fn surface(t: &Type, left_of_arrow: bool, f: &mut fmt::Formatter) -> fmt::Result {
    match t {
        Type::Fun(a, b) => {
            if left_of_arrow {
                f.write_str("(")?;
            }
            surface(a, true, f)?;
            f.write_str(" -> ")?;
            surface(b, false, f)?;
            if left_of_arrow {
                f.write_str(")")?;
            }
            Ok(())
        }
        Type::Pair(a, b) => {
            // `(Pair A (Pair B C))` as `(A, B, C)`, as the surface writes and reads it.
            f.write_str("(")?;
            surface(a, false, f)?;
            let mut rest = &**b;
            while let Type::Pair(x, y) = rest {
                f.write_str(", ")?;
                surface(x, false, f)?;
                rest = y;
            }
            f.write_str(", ")?;
            surface(rest, false, f)?;
            f.write_str(")")
        }
        Type::Vec(n, a) => {
            f.write_str("Vec<")?;
            surface(a, false, f)?;
            f.write_str(", ")?;
            length(n, f)?;
            f.write_str(">")
        }
        Type::Adt(name, args) if !args.is_empty() => {
            write!(f, "{name}<")?;
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                surface(a, false, f)?;
            }
            f.write_str(">")
        }
        // Names, type parameters and the base types read the same in both syntaxes.
        other => write!(f, "{other}"),
    }
}

// `3`, `n` or `n + m + 1`. A length the checker hasn't solved yet is `_`, as an unknown type is:
// its number (`?0` in the core) means nothing to someone reading the surface syntax.
fn length(n: &Index, f: &mut fmt::Formatter) -> fmt::Result {
    let mut parts: Vec<String> = n
        .terms
        .iter()
        .map(|t| match t {
            Term::Meta(_) => "_".to_string(),
            Term::Var(x) => x.clone(),
        })
        .collect();
    if n.constant > 0 || parts.is_empty() {
        parts.push(n.constant.to_string());
    }
    f.write_str(&parts.join(" + "))
}

#[cfg(test)]
mod tests {
    use super::*;


    fn nat() -> Box<Type> {
        Box::new(Type::Nat)
    }

    #[test]
    fn types_in_each_syntax() {
        let n1 = Index { constant: 1, terms: vec![Term::Var("n".into())] };
        let v = Type::Vec(n1, nat());
        assert_eq!(v.show(Syntax::Core).to_string(), "(Vec (+ n 1) Nat)");
        assert_eq!(v.show(Syntax::Surface).to_string(), "Vec<Nat, n + 1>");
        let f = Type::Fun(Box::new(Type::Fun(nat(), nat())), nat());
        assert_eq!(f.show(Syntax::Surface).to_string(), "(Nat -> Nat) -> Nat");
        let p = Type::Pair(nat(), Box::new(Type::Pair(Box::new(Type::Bool), nat())));
        assert_eq!(p.show(Syntax::Surface).to_string(), "(Nat, Bool, Nat)");
        let l = Type::Adt("List".into(), vec![Type::Var("A".into())]);
        assert_eq!(l.show(Syntax::Core).to_string(), "(List A)");
        assert_eq!(l.show(Syntax::Surface).to_string(), "List<A>");
        assert_eq!(Syntax::Surface.quantity(Affine::Many), "`shared`");
        assert_eq!(Syntax::Core.quantity(Affine::Many), "ω");
    }
}
