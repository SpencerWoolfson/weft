# Language reference

Weft is an early-stage language that compiles to interaction nets: a graph of small, local rewrite
rules, not a bytecode VM. This document describes the language you write programs in: its syntax
and types. New to Weft? [Getting started](getting-started.md) is a ten-minute tour. To change the compiler or runtime, read `runtime-notes.md` and `CLAUDE.md` instead.

Programs are written in Weft's syntax, which borrows from Rust and Lean, in `.wf` files. The
compiler reads them into a small core language of S-expressions, which it then type-checks and
compiles. `.sexpr` files in the core language still run; the appendix shows how each form is
written there.

```
fn gcd(a: Nat, b: Nat) -> Nat {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn main() -> Nat {
    gcd(12, 18)
}
```

## Running a program

```
weft run program.wf
weft run program.wf numbers.txt names.txt
```

`weft` runs `main` on every core. Each file after the program is the input of one of `main`'s parameters, in order, and `-` stands for stdin. A `.csv` or `.json` file is read at its parameter's type (see "Reading CSV and JSON files"); other text fills a `Stream` or `Lines` (see "Console I/O"). With no files, a `main` with one parameter reads stdin; a `main` without parameters doesn't read it. The result prints to stdout, the way Weft writes values:

| Type returned | Printed as | Example |
|---|---|---|
| `Nat` | the number | `1335` |
| `W32` | the bits as an unsigned number, with `w` | `5w`; `0w -% 1w` prints `4294967295w` |
| `Bool` | `true` or `false` | |
| `(A, B)` | in parentheses | `(7, true)`; `(1, 2, 3)` |
| `String` | quoted | `"foobar"` |
| `Array` | its contents | `[0, 9, 0]` |
| `Vec<T, n>` | in brackets | `[4, 8, 12]` |
| an enum value | its variant and fields | `Cons(1, Cons(2, Nil))` |
| a struct value | its name and named fields | `Person { name: "ada", age: 36 }` |
| a function | `<function>` | |

Options go before the file:

- `--threads <n>` runs on n threads. `--threads 1` uses the single-threaded runtime, the reference.
- `--nodes <m>` fixes the heap, in nodes, on more than one thread. Without it, the heap starts at 2^20 nodes and grows eight times over, up to 2^26, whenever a run fills it.
- `--time` prints the number of interactions and the run time on stderr.

A program that fails at run time stops with a message, such as `error: overflow: 3 - 5` or `error: get out of bounds`, and exits with status 1. `weft help` lists every command.

## Types

| Type | What it holds |
|---|---|
| `Nat` | an unsigned integer below 2^32, with checked arithmetic |
| `W32` | a 32-bit machine word, with no sign of its own; each operation chooses how to read it |
| `Bool` | `true` or `false` |
| `Array` | a growable array of Nats |
| `String` | UTF-8 text, indexed by Unicode scalar value |
| `Stream` | a lazy sequence of Nats |
| `Lines` | a lazy sequence of lines of text |
| `A -> B` | a function from `A` to `B` |
| `(A, B)` | a pair; `(A, B, C)` means `(A, (B, C))` |
| `Vec<T, n>` | a vector of `n` values of type `T` |
| an enum name | a type the program declares (see "Enums") |

The arrow groups to the right: `Nat -> Nat -> Nat` is `Nat -> (Nat -> Nat)`, a function of two
arguments.

## Vector lengths and implicit parameters

A vector's length is part of its type. It is a number (`Vec<Nat, 8>`), a name (`Vec<Nat, n>`), or
a sum of those (`Vec<Nat, n + 1>`). Every length is at least 1, since a vector has at least one
value, so a name stands for 1 or more: `Vec<Nat, n + 2>` holds three values or more.

A length name in a signature is an **implicit parameter**: a parameter that callers never pass,
because the checker finds it from the arguments. A single-letter name like `n` is declared for you.
To declare it yourself, write it in angle brackets after the function's name:

```
fn second<n: Nat>(v: Vec<Nat, n + 2>) -> Nat {
    let (_, x, _) = v;
    x
}
```

`second([1, 2, 3])` is `2`: the checker sets `n` to 1. The compiler makes one copy of `second`
for each length it is called with, so a length costs nothing at run time.

## Operators

Operators follow Rust's precedence. From loosest to tightest:

| Operators | Notes |
|---|---|
| `\|x\| e` | a closure (see "Closures") |
| `\|>` | the pipe (see "Closures") |
| `\|\|` | Bool or |
| `&&` | Bool and |
| `==` `!=` `<` `>` `<=` `>=` | comparisons; they don't chain, so write `a < b && b < c` |
| `\|` | bitwise or |
| `^` | bitwise xor |
| `&` | bitwise and |
| `<<` `>>` | shifts |
| `+` `-` | |
| `*` `/` `%` | |
| `!` | Bool not |
| `f(x)` | a call |

As in Rust, and unlike C, the bit operators bind tighter than comparisons: `x & 1 == 0` means
`(x & 1) == 0`.

On `Nat`, `+`, `-` and `*` are **checked**: `0 - 1`, overflow past 2^32, and division or `%` by
zero are errors, not wraparound. `min(a, b)` and `max(a, b)` are written as calls. The shift
count is taken mod 32.

```
fn main() -> Nat {
    (2 + 3) + (12 & 10) + (1 << 4) + min(4, 9)    // 33
}
```

`==` and `!=` work on `Nat`, `Bool` and `String`. The other comparisons work on `Nat`.

## Machine words (W32)

`W32` is a 32-bit word with no sign of its own. Each operation chooses how to read the bits, named
by a letter after the operator: `u` for unsigned and checked (an out-of-range result is an error),
`s` for signed and checked, and `%` for wrapping mod 2^32 (only for `+`, `-` and `*`).

| Operation | Unsigned | Signed | Wrapping |
|---|---|---|---|
| add | `+u` | `+s` | `+%` |
| subtract | `-u` | `-s` | `-%` |
| multiply | `*u` | `*s` | `*%` |
| divide | `/u` | `/s` | |
| remainder | `%u` | `%s` | |
| compare | `<u` `>u` `<=u` `>=u` | `<s` `>s` `<=s` `>=s` | |
| min / max | `minu(a, b)` / `maxu(a, b)` | `mins(a, b)` / `maxs(a, b)` | |
| shift right | `>>u` | `>>s` | |

`<<` is a plain left shift. The letter must touch the operator: `a -s b` is signed subtraction,
but `a - s` subtracts a variable named `s`.

```
fn main() -> W32 {
    5w +s -3w    // #2
}
```

`w32(n)` converts a Nat to a W32 with the same bits, and `natu(w)` converts a W32 to a Nat, reading
it as unsigned.

## Control flow

`if` takes a `Bool` and two blocks of the same type. The `else` is required, since both branches
give a value. `else if` chains:

```
fn classify(a: Nat) -> Nat {
    if a < 1 { 0 } else if a < 5 { 1 } else { 2 }
}
```

`match` on a `Nat` has one arm for each value `0, 1, 2, …` in order, then a last arm that binds
whatever is left:

```
fn main() -> Nat {
    match 4 {
        0 => 0,
        1 => 1,
        n => n + 100,    // 104
    }
}
```

`match` on an enum has one arm for each variant (see "Enums").

## Blocks and `let`

A block is `{ … }` holding `let`s, each ending in `;`, then the expression that is its value. Each
`let` sees the ones before it.

```
fn main() -> Nat {
    let x = 10;
    let (a, b) = (x, 20);
    let (p, q, r) = (1, 2, 3);
    a + b + p + q + r    // 36
}
```

`_` in a pattern drops that part: `let (n, _) = read(input);`.

Values never change in place, so there is no `let mut`. To change a value, bind the new one with
another `let`. Statements that don't bind anything, such as `f(x);`, aren't allowed: they could
only throw the value away.

## Closures and the pipe

A **closure** is an anonymous function: `|x: Nat| x + 1`. With several parameters it is
`|a: Nat, b: Nat| a + b`. Write a parameter's type when the context doesn't fix it.

Functions are values, so they can be passed around. A function parameter used more than once must
be marked `shared` (see "Quantities"):

```
fn apply_twice(shared f: Nat -> Nat, x: Nat) -> Nat {
    f(f(x))
}

fn main() -> Nat {
    apply_twice(|n: Nat| n + 1, 5)    // 7
}
```

The **pipe** `x |> f(a)` means `f(a, x)`: the left side becomes the last argument. `x |> f` means
`f(x)`. So `5 |> double |> add(1)` is `add(1, double(5))`.

## Quantities

A **quantity** is a mark on a binder that says how many times the body may use it. There are three:

- `once`: at most once. A value that isn't used is dropped.
- `shared`: any number of times. The value is shared, not computed again.
- `erased`: only in types, never at run time. Implicit parameters, such as vector lengths, are the
  only such binders for now.

The word goes before the binder's name, on a parameter or a `let`:

```
fn sum(shared a: Array, i: Nat, acc: Nat) -> Nat {
    if i < len(a) { sum(a, i + 1, acc + get(a, i)) } else { acc }
}

fn main() -> Nat {
    let shared a = array(4, 3);
    let once k = 2;
    sum(a, 0, 0) + k    // 14
}
```

### Defaults

A binder without a quantity gets its type's default, as in Rust, where numbers are `Copy` and other
values move:

| Type | Default |
|---|---|
| `Nat`, `W32`, `Bool`, and pairs and vectors of them | `shared` |
| everything else: enums, arrays, strings, functions, streams | `once` |

So a program that only shares numbers needs no marks.

### What the checker rejects

**A binder used more than its quantity allows.** Uses that both run add up. Uses in different
branches of an `if` or a `match` count once, because only one branch runs.

```
fn len2(xs: Array) -> Nat {
    len(xs) + len(xs)
}
```
```
2:9: `xs` has quantity `once` but is used more than once
  2:9  `xs`
  2:19  `xs`
  help: mark it `shared` to share it, as `shared xs: Array` or `let shared xs = …;`
```

`if b { len(xs) } else { len(xs) }` is fine: there is one use in each branch.

**`shared` on a value that can't be shared.** Console streams, `Stream` and `Lines`, can't be
copied. Neither can an enum, pair or vector that holds one or that holds a function, nor a value
whose type is a type parameter (see "Generic enums and functions").

### Sharing functions

A function can be shared only as a **function pointer**: a function value whose net is a reference
to a definition, so sharing it copies the reference, not the function. These are function pointers:

- a function declared with `fn` and at least one parameter, named as a value: `square`;
- an enum variant named as a value: `Cons`;
- a closure that uses no local variable: `|x: Nat| x * x`. The compiler turns it into a function of
  its own;
- a local that is itself a shared function.

These are not, because they hold values they captured:

- a closure that uses a local variable: `|x: Nat| x + y`;
- a partial application: `add(5)`;
- a function with no parameters, which is evaluated where it is used.

So `shared` on a function is allowed where the checker sees every value the binder receives:

- **on a function's parameter.** Every call must then pass a function pointer there. The function
  can't be passed around without that argument, since then no call could be checked.
- **on a `let`.** Its value must be a function pointer.

A closure's own parameter can't share a function, because its callers aren't known.

```
fn twice(shared f: Nat -> Nat, x: Nat) -> Nat {
    f(f(x))
}

fn square(x: Nat) -> Nat {
    x * x
}

fn main() -> Nat {
    twice(square, 2) + twice(|x: Nat| x + 1, 0)    // 16 + 2: 18
}
```

Passing a closure that captures a local is an error:

```
fn twice(shared f: Nat -> Nat, x: Nat) -> Nat {
    f(f(x))
}

fn main() -> Nat {
    let y = 4;
    twice(|x: Nat| x + y, 0)
}
```
```
7:12: `twice` shares its parameter `f`, so it needs a function pointer here, not a closure: pass a definition, a constructor, or a closure that uses no local variable
```

To share a closure's work, pass the values it captures as arguments instead: a function
`twice_add(shared y: Nat, x: Nat)` can compute `x + y` twice.

**Why.** Sharing a value copies its net. Copying a function's net would copy the copies inside it,
and the runtime can't always keep those copies paired. A function pointer is one node, so copying
it is always safe.

## Tuples

`(a, b)` builds a pair of type `(A, B)`, and `(a, b, c)` builds `(a, (b, c))`. Take one apart with
a `let`: `let (a, b) = p;`.

## Vectors, sorting and top-k

`[e1, e2, …, en]` builds a `Vec<T, n>`. A vector has at least one value. It is a chain of pairs,
so `let (first, rest) = v;` takes it apart.

`sort(v)` sorts a vector of Nats in ascending order, and `top(k, v)` keeps the `k` largest. Both
compile to a sorting network sized to the vector's length, so there is no loop at run time.

```
fn main() -> Vec<Nat, 8> {
    sort([37, 12, 51, 8, 23, 4, 19, 31])
}
// [4, 8, 12, 19, 23, 31, 37, 51]
```

Both also take the values directly: `sort(9, 2, 7, 4)` and `top(2, 9, 2, 7)`.

## Arrays

`array(n)` makes an array of `n` zeros, and `array(n, v)` fills it with `v` instead. `len`, `get`,
`set`, `push` and `pop` work on an `Array` as they do on a `String` (next section).

```
fn bump(shared h: Array, i: Nat) -> Array {
    set(h, i, get(h, i) + 1)
}
```

`h` is used twice, so it is marked `shared`. `set` changes the array in place when nothing else
holds it, and copies it otherwise.

## Strings

A `String` is UTF-8 text, indexed by Unicode scalar value, not by byte. `cat(a, b)` concatenates
two strings. `len`, `get`, `set`, `push` and `pop` read and grow a string as they do an `Array`.

```
fn main() -> Nat {
    len("hello") + get("hello", 1)    // 5 + 101, the scalar value of 'e': 106
}
```

`cat("foo", "bar")` is `"foobar"`.

## Console I/O

A program talks to the console by taking a `Stream` or `Lines` and returning one. There is no
"read a line" effect: input and output are values.

- `end()` is the empty `Stream` or the empty `Lines`, whichever the context expects.
- `link(e, rest)` puts one Nat in front of a `Stream`.
- `print(e)` writes `e` and ends the output; `print(e, rest)` writes `e` and continues with
  `rest`. `println` does the same for `Lines`.
- `read(s)` reads the next Nat from a `Stream` and returns the pair `(n, rest)`. `readln` reads the
  next line from `Lines` in the same way.

```
fn main() -> Stream {
    print(1, print(2))    // writes "1\n2\n"
}
```

```
fn main(input: Stream) -> Stream {
    let (n, _) = read(input);
    print(n + 1)    // input "41", output "42\n"
}
```

```
fn main(input: Lines) -> Lines {
    let (s, _) = readln(input);
    println(cat(s, "!"))    // input "yo", output "yo!\n"
}
```

A `Stream` parameter reads its input as Nats separated by whitespace, and a `Lines` parameter
reads its input one line per entry. `main` can take several, each with its own input file, given
in order after the program: `weft run diff.wf old.txt new.txt`. A `-` in place of a file is stdin.
With no files, a `main` with one parameter reads stdin. When `main` takes nothing, stdin isn't
read.

## Enums

An **enum** is a type the program declares, listing its variants. A variant is a name with its
field types in parentheses, or a name alone if it has no fields. An enum can mention itself, so
it can be recursive:

```
enum List {
    Nil,
    Cons(Nat, List),
}
```

A variant is built by calling it, `Cons(1, Nil)`, or naming it if it has no fields, `Nil`. A
`match` takes a value apart, one arm per variant:

```
fn sum(xs: List) -> Nat {
    match xs {
        Nil => 0,
        Cons(x, rest) => x + sum(rest),
    }
}
```

An arm whose body is a block needs no comma after it.

### Nested patterns

Patterns nest: a field can be matched by another variant, a tuple, a number, a name or `_`. The
arms are tried from top to bottom.

```
fn first_two(xs: List) -> Nat {
    match xs {
        Cons(a, Cons(b, _)) => a + b,
        Cons(a, Nil) => a,
        Nil => 0,
    }
}
```

The checker rejects a `match` that misses a case, and names a value it doesn't cover.

### Folds

`foldl(f, z, xs)` and `foldr(f, z, xs)` fold a list shaped like the `List` above, one with a
`Nil` and a `Cons(head, tail)`:

```
fn add(a: Nat, b: Nat) -> Nat { a + b }

// foldl(add, 0, Cons(1, Cons(2, Cons(3, Nil)))) is ((0 + 1) + 2) + 3: 6
```

### Generic enums and functions

An enum can take **type parameters**, written in angle brackets after its name. A function takes
them the same way, as implicit parameters that callers never pass. A single capital letter in a
signature, such as `A`, is declared for you.

```
enum List<A> {
    Nil,
    Cons(A, List<A>),
}

fn length<A>(xs: List<A>) -> Nat {
    match xs {
        Nil => 0,
        Cons(_, r) => 1 + length(r),
    }
}
```

`length(Cons(true, Nil))` and `length(Cons(1, Nil))` run the same compiled `length`: types are
erased, so one copy serves every type. Inside `length`, a value of type `A` can be used at most
once, because `A` could be a type that can't be shared (see "Quantities").

## Structs

A **struct** is a type the program declares with named fields. It is an enum with one variant,
whose fields go by name instead of by position:

```
struct Person {
    name: String,
    age: Nat,
}
```

A struct value names every field once, in any order. A field whose value is a variable of the
same name can be written alone:

```
fn ada(age: Nat) -> Person {
    Person { name: "ada", age }      // the same as `age: age`
}
```

A pattern takes fields by name, in a `let` or a `match`. `..` at the end drops the fields the
pattern doesn't name, and a field's pattern can be any pattern:

```
fn older(p: Person) -> Person {
    let Person { name, age } = p;
    Person { name, age: age + 1 }
}

fn adults(people: List<Person>) -> Nat {
    match people {
        Nil => 0,
        Cons(Person { age, .. }, rest) => if age >= 18 { 1 + adults(rest) } else { adults(rest) },
    }
}
```

A struct can take type parameters, as an enum can: `struct Both<A, B> { first: A, second: B }`.
A `let` can also take apart a variant of an enum with only one variant, `let P(a, b) = p;`; for
an enum with more, use `match`.

A struct is a value of quantity `once` by default, like an enum, so `p` can be taken apart once.
Take every field you need in one pattern. Reading one field as `p.age` isn't in Weft yet.

## Reading CSV and JSON files

A parameter of `main` can be any data without functions inside: numbers, Booleans, strings,
tuples, vectors, and enums and structs of these. Give a `.csv` or `.json` file for it, and `weft`
reads the file at the parameter's type:

```
struct Person { name: String, age: Nat }
enum List<T> { Nil, Cons(T, List<T>) }

fn adults(people: List<Person>) -> Nat {
    match people {
        Nil => 0,
        Cons(Person { age, .. }, rest) => if age >= 18 { 1 + adults(rest) } else { adults(rest) },
    }
}

fn main(people: List<Person>) -> Nat {
    adults(people)
}
```

```
$ cat people.csv
name,age,city
ada,36,London
"Babbage, C",17,London
$ weft run adults.wf people.csv
1
```

A struct's fields take the CSV columns of the same name, in any order, and other columns are
ignored. The same program reads `[{"name": "ada", "age": 36}, {"age": 17, "name": "Babbage, C"}]`
from a `.json` file.

| In the file | Weft type |
|---|---|
| a number; a CSV cell of digits | `Nat`, or `W32`, which also takes a negative one as its 32 bits (`-3` prints as `4294967293w`) |
| `true` / `false` | `Bool` |
| a JSON string; any CSV cell | `String` |
| a JSON array of n items; a CSV row of n cells | a tuple or a `Vec<T, n>` |
| a JSON array; a CSV file's rows | a list enum (below) |
| a JSON object; a CSV row under a header | a struct, each field by its name |
| a JSON array of the fields, in order; a CSV row | an enum with one variant, or a struct |
| `null`; an empty CSV cell; a missing key or column | an option enum's variant without fields |

Enums are recognised by their shape, so any names work:
- a **list** has a variant without fields and one whose fields are an item and the list itself,
  like `List<T>` above;
- an **option** has a variant without fields and one with a single field, like
  `enum Opt<T> { Nothing, Just(T) }`;
- an enum with **one variant** is a record, read from its fields in order.

Other enums can't be read from a file yet.

- **Structs** read by name. A key or column the struct doesn't have is ignored; one it has but
  the file lacks is an error, unless that field is an option, which is then its variant without
  fields. From a JSON array, or a CSV file read with `--no-header`, a struct reads its fields in
  order, as a one-variant enum does.
- **CSV.** The first row is a header: it names the columns and isn't data. `--no-header` reads it
  as data, and columns then fill fields by position. A file with one column also fills a list of
  single values, such as `List<Nat>` or `Vec<Nat, 3>`.
- **JSON.** An object fills only a struct. For an enum with one variant, give its fields as an
  array, in order.
- **Vectors** on `main` need a written length, `Vec<Nat, 3>`, and the file must have exactly that
  many items.
- **Numbers** must fit their type. A `Nat` holds 0 to 4,294,967,295; a `W32` holds any 32-bit
  value, from -2,147,483,648 to 4,294,967,295. Weft has no fractional numbers yet, so `3.5` is an
  error.

An error names the file, the place and the problem:

```
people.csv: line 3, column 2: expected a Nat, found `abc`
data.json: at [1][0]: expected a String, found the number 7
data.json: at [0]: no key `age`, which `Person` needs
```

The whole file is read before the program starts, so it must fit in memory.

## Worked example

From `programs/fold-early-exit.wf`: a fold that stops before the end of the list. It writes the
recursion with `match` and `if` instead of calling `foldl`, which always visits every element.

```
enum List {
    Nil,
    Cons(Nat, List),
}

fn upto(high: Nat, k: Nat) -> List {
    if k > high { Nil } else { Cons(k, upto(high, k + 1)) }
}

fn bump(n: Nat) -> Nat {
    n * 3 + 2
}

fn fold_early(xs: List, acc: Nat) -> Nat {
    match xs {
        Nil => acc,
        Cons(x, rest) => {
            let a = acc + bump(x);
            if a > 20 { a } else { fold_early(rest, a) }
        }
    }
}

fn main() -> Nat {
    fold_early(upto(8, 1), 0)    // 24
}
```

More programs live in `programs/`, each as a `.wf` file and its `.sexpr` twin: search
(`minimax.wf`, `nqueens.wf`), data structures (`fingertree.wf`), sorting networks (`sort8.wf`,
`top3of8-vec.wf`) and generics (`generics.wf`).

## Appendix: the S-expression core

The compiler reads every `.wf` program into the core language, written as S-expressions, before
checking it. A `.sexpr` file is written in the core directly, and errors in it are reported in the
core's spelling. Each form maps as follows.

| Weft | Core |
|---|---|
| `// comment` | `; comment` |
| `fn f(x: Nat, shared g: Nat -> Nat) -> Nat { e }` | `(def (f (x Nat) (ω g (-> Nat Nat))) Nat e)` |
| `fn f<n: Nat, A>(…)` | `(def (f (? n Nat) (? A Type) …) …)` |
| `fn main() -> Nat { e }` | `(def (main) Nat e)` |
| `f(a, b)` | `(f a b)` |
| `a + b`, `a <u b`, `!b` | `(+ a b)`, `(<u a b)`, `(not b)` |
| `a && b`, `a \|\| b` | `(and a b)`, `(or a b)` |
| `if c { a } else { b }` | `(if c a b)` |
| `{ let x = e; let (a, b) = p; body }` | `(let (x e) (let ((a b) p) body))` |
| `let shared x = e;` | `(let (ω x e) …)` |
| `\|x: Nat\| e` | `(fn (x Nat) e)` |
| `(a, b)` | `(pair a b)` |
| `[a, b, c]` | `(vec a b c)` |
| `Vec<Nat, n + 1>`, `(A, B)`, `A -> B` | `(Vec (+ n 1) Nat)`, `(Pair A B)`, `(-> A B)` |
| `enum List<A> { Nil, Cons(A, List<A>) }` | `(data (List A) (Nil) (Cons A (List A)))` |
| `match xs { Nil => a, Cons(x, r) => b }` | `(match xs ((Nil) a) ((Cons x r) b))` |
| `struct Person { name: String, age: Nat }` | `(struct Person (name String) (age Nat))` |
| `Person { age: 36, name: n }` | `(Person.mk n 36)`, the fields in declared order |
| `let Person { age, .. } = p; e` | `(match p ((Person.mk _ age) e))` |
| `shared`, `once`, `erased` | `ω` (or `w`), `1`, `0` |
| `sum_range` | `sum-range` |

The core's `match` on an enum takes one variant at a time, with names for its fields; Weft's nested
patterns compile to several of these. The core also has `cond`, a chain of tests ending in `else`:
`(cond ((< a 1) 0) ((< a 5) 1) (else 2))`. Weft writes it with `else if`.
