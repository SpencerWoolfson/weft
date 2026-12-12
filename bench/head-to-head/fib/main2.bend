# A1: naive tree-recursive Fibonacci (same algorithm as our fib.ic).
# Bend 2 termination uses Nat fuel via match; port the algorithm, not Bend's encodings.
# Expected: fib(10) = 55.

import Base

def fib(+n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      match p:
        case 0n:
          1
        case 1n+q:
          a = fib(1n+q)
          b = fib(q)
          (a + b : U32)

def main() -> U32:
  fib(10n)
