//! Quantities: how many times a binder may be used (`work/quantities.md` §1a–§1c).
//!
//! The checker is written once for any [`Quantity`], an affine semilattice-ordered commutative
//! semiring: a commutative semiring (`ZERO`, `ONE`, `add`, `mul`) with a join (`join`) that `add`
//! and `mul` distribute over, and `ZERO` at the bottom. The order is derived from the join:
//! `p ≤ q` when `p ∨ q = q`. [`Affine`], the quantities 0, 1 and ω, is the one implementation
//! for now; [`check_laws`] tests any implementation against the laws on a list of its elements.

use std::fmt;

/// An affine semilattice-ordered commutative semiring of quantities.
///
/// A trait rather than a fixed enum so the checker can be generic, `fn uses<Q: Quantity>(…)`:
/// Rust compiles one copy per semiring, so the genericity costs nothing at run time.
/// `Copy` because quantities are small values passed around freely.
pub trait Quantity: Copy + Eq + fmt::Debug + fmt::Display {
    /// Not used.
    const ZERO: Self;
    /// Used once.
    const ONE: Self;

    /// Uses of two subterms that both run.
    fn add(self, other: Self) -> Self;
    /// Uses scaled by a parameter's quantity.
    fn mul(self, other: Self) -> Self;
    /// Uses of two branches, of which only one runs: the least upper bound.
    fn join(self, other: Self) -> Self;

    /// A quantity as written in a binder, such as `"ω"`, or `None` if it names none.
    fn parse(written: &str) -> Option<Self>;
    /// The spellings `parse` accepts, for error messages.
    const SPELLINGS: &'static str;

    /// The order, derived from the join.
    fn le(self, other: Self) -> bool {
        self.join(other) == other
    }

    /// `1 + … + 1`, k times: a syntactic count of uses as a quantity.
    fn of_nat(k: usize) -> Self {
        (0..k).fold(Self::ZERO, |q, _| q.add(Self::ONE))
    }

    /// Whether a binder at this quantity may be copied: `2 ≤ q` (`work/quantities.md` §3).
    fn allows_copy(self) -> bool {
        Self::of_nat(2).le(self)
    }
}

/// The affine quantities 0 ≤ 1 ≤ ω: unused, used at most once, used any number of times.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Affine {
    Zero,
    One,
    Many,
}

impl Quantity for Affine {
    const ZERO: Self = Affine::Zero;
    const ONE: Self = Affine::One;
    const SPELLINGS: &'static str = "0, 1 or ω (ASCII: w)";

    fn parse(written: &str) -> Option<Self> {
        match written {
            "0" => Some(Affine::Zero),
            "1" => Some(Affine::One),
            "ω" | "w" => Some(Affine::Many),
            _ => None,
        }
    }

    fn add(self, other: Self) -> Self {
        match (self, other) {
            (Affine::Zero, q) | (q, Affine::Zero) => q,
            _ => Affine::Many, // 1 + 1 = ω, and anything nonzero plus ω is ω
        }
    }

    fn mul(self, other: Self) -> Self {
        match (self, other) {
            (Affine::Zero, _) | (_, Affine::Zero) => Affine::Zero,
            (Affine::One, q) | (q, Affine::One) => q,
            _ => Affine::Many,
        }
    }

    // The order is a chain, so the join is the larger. The derived `Ord` follows the
    // declaration order Zero < One < Many, which is that chain.
    fn join(self, other: Self) -> Self {
        self.max(other)
    }
}

impl fmt::Display for Affine {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Affine::Zero => "0",
            Affine::One => "1",
            Affine::Many => "ω",
        })
    }
}

/// Checks the laws of an affine semilattice-ordered commutative semiring on every combination of
/// `elems`, and returns the first one that fails. Exhaustive, so `elems` should be small: all of a
/// finite semiring, or a sample of an infinite one.
pub fn check_laws<Q: Quantity>(elems: &[Q]) -> Result<(), String> {
    let (z, o) = (Q::ZERO, Q::ONE);
    let law = |ok: bool, name: &str, args: &[Q]| if ok { Ok(()) } else { Err(format!("{name} fails at {args:?}")) };
    for &p in elems {
        law(p.add(z) == p, "0 is the unit of +", &[p])?;
        law(p.mul(o) == p, "1 is the unit of ×", &[p])?;
        law(p.mul(z) == z, "0 annihilates", &[p])?;
        law(p.join(p) == p, "∨ is idempotent", &[p])?;
        law(z.join(p) == p, "0 is the bottom", &[p])?;
        for &q in elems {
            law(p.add(q) == q.add(p), "+ commutes", &[p, q])?;
            law(p.mul(q) == q.mul(p), "× commutes", &[p, q])?;
            law(p.join(q) == q.join(p), "∨ commutes", &[p, q])?;
            for &r in elems {
                let args = [p, q, r];
                law(p.add(q).add(r) == p.add(q.add(r)), "+ is associative", &args)?;
                law(p.mul(q).mul(r) == p.mul(q.mul(r)), "× is associative", &args)?;
                law(p.join(q).join(r) == p.join(q.join(r)), "∨ is associative", &args)?;
                law(p.mul(q.add(r)) == p.mul(q).add(p.mul(r)), "× distributes over +", &args)?;
                law(p.add(q.join(r)) == p.add(q).join(p.add(r)), "+ distributes over ∨", &args)?;
                law(p.mul(q.join(r)) == p.mul(q).join(p.mul(r)), "× distributes over ∨", &args)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Affine; 3] = [Affine::Zero, Affine::One, Affine::Many];

    #[test]
    fn affine_satisfies_the_laws() {
        check_laws(&ALL).unwrap();
    }

    #[test]
    fn affine_counts() {
        assert_eq!(Affine::of_nat(0), Affine::Zero);
        assert_eq!(Affine::of_nat(1), Affine::One);
        assert_eq!(Affine::of_nat(5), Affine::Many);
        assert!(Affine::Zero.le(Affine::One) && Affine::One.le(Affine::Many));
        assert!(!Affine::Many.le(Affine::One));
        assert_eq!(ALL.map(Affine::allows_copy), [false, false, true]);
        assert_eq!(["0", "1", "ω", "w", "2"].map(Affine::parse), [Some(Affine::Zero), Some(Affine::One), Some(Affine::Many), Some(Affine::Many), None]);
    }

    // The law checker itself must catch a broken semiring: here `+` is max, so 1 + 1 = 1, which
    // is fine, but × is also max, so 0 no longer annihilates.
    #[test]
    fn the_law_checker_catches_a_broken_semiring() {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct Broken(u8);
        impl fmt::Display for Broken {
            fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
                write!(f, "{}", self.0)
            }
        }
        impl Quantity for Broken {
            const ZERO: Self = Broken(0);
            const ONE: Self = Broken(1);
            const SPELLINGS: &'static str = "0 or 1";
            fn parse(_: &str) -> Option<Self> {
                None
            }
            fn add(self, o: Self) -> Self {
                Broken(self.0.max(o.0))
            }
            fn mul(self, o: Self) -> Self {
                Broken(self.0.max(o.0))
            }
            fn join(self, o: Self) -> Self {
                Broken(self.0.max(o.0))
            }
        }
        let err = check_laws(&[Broken(0), Broken(1)]).unwrap_err();
        assert!(err.contains("1 is the unit of ×") || err.contains("0 annihilates"), "{err}");
    }
}
