# A3: tree-split sum of [0, n) mod 2^24.

import Base

@unsafe def sum_range_go(lo: Nat, hi: Nat, d: Nat) -> U32:
  match d:
    case 0n:
      0
    case 1n+p:
      match p:
        case 0n:
          U32.from_nat(lo)
        case 1n+_:
          half = Pair.fst(Nat, Nat, Nat.divmod(d, 2n))
          mid = Nat.add(lo, half)
          a b = sum_range_go(lo, mid, Nat.sub(mid, lo)) sum_range_go(mid, hi, Nat.sub(hi, mid))
          U32.add(a, b)

def main() -> U32:
  U32.and(sum_range_go(0n, 1000000n, 1000000n), 16777215)
