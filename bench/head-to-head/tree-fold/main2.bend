# A5: build balanced leaf tree then fold (+). Depth 16.

import Base

type Tree is Data:
  Leaf{n: U32}
  Node{l: Tree, r: Tree}

def build(+depth: Nat, +seed: U32) -> Tree:
  match depth:
    case 0n:
      Leaf{U32.mod(seed, 10)}
    case 1n+p:
      l = build(p, U32.mod(U32.add(U32.mul(seed, 31), 7), 1000))
      r = build(p, U32.mod(U32.add(U32.mul(seed, 17), 3), 1000))
      Node{l, r}

def fold(t: Tree) -> U32:
  match t:
    case Leaf{+n}:
      n
    case Node{+l, +r}:
      U32.mod(U32.add(fold(l), fold(r)), 1000)

def main() -> U32:
  fold(build(16n, 1))
