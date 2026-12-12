# A2: sequential sum 0..(n-1) mod 2^24.

import Base

def go(+i: Nat, acc: U32) -> U32:
  match i:
    case 0n:
      acc
    case 1n+p:
      go(p, U32.add(acc, U32.from_nat(p)))

def main() -> U32:
  U32.and(go(1000000n, 0), 16777215)
