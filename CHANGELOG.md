# Changes

Each release of Weft, newest first. Version numbers follow [semantic versioning](https://semver.org): while the first number is 0, a new second number (0.1, 0.2) may break programs, and a new third number (0.0.1) only fixes bugs.

## 0.0.0, the first release

- **The `.wf` language**, Rust-like: functions, `let`, `if`, `match` with nested patterns, closures and the pipe `|>`.
- **Data types:** enums with type parameters, and structs with named fields.
- **Vectors** whose length is part of their type, with implicit length parameters; `sort` and `top` compile to sorting networks.
- **Quantities:** values other than numbers and Booleans are used at most once unless marked `shared`, and the checker enforces it.
- **The `weft` command:** `weft run` on every core or on the single-threaded reference runtime, `weft trace` for drawings of a run, and `weft emit-rs`.
- **Input** from stdin, and from CSV and JSON files read at `main`'s parameter types.
