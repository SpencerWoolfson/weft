//! Surface spellings the sugar grammar knows (`proposals/done/sugar-layer.md` Phase 4).
//!
//! String tables only: `lang` keeps the typed `Op` / `WORD_OPS` enums for check and lower.

/// W32 comparison sugar written with `<u` / `<s` (`>u`, `<=s`, …).
pub const WORD_DERIVED: [&str; 6] = [">u", ">s", "<=u", "<=s", ">=u", ">=s"];

/// Nat / Bool ops that take expression arguments (not the derived sugar above).
pub const OPS: [&str; 16] = [
    "+", "-", "*", "/", "%", "<", "==", "min", "max", "&", "|", "^", "<<", ">>", "and", "or",
];

/// W32 ops with a mode letter in the spelling.
pub const WORD_OPS: [&str; 21] = [
    "+u", "+s", "+%", "-u", "-s", "-%", "*u", "*s", "*%", "/u", "/s", "%u", "%s", "<u", "<s",
    "minu", "mins", "maxu", "maxs", ">>u", ">>s",
];

/// Heads whose arguments are expressions (core special forms and ops).
pub fn is_core_head(word: &str) -> bool {
    matches!(
        word,
        "end" | "link" | "cat" | "print" | "read" | "println" | "readln" | "pair" | "if" | "vec"
            | "array" | "len" | "get" | "set" | "push" | "pop" | "w32" | "natu" | "and" | "or"
    ) || OPS.contains(&word)
        || WORD_OPS.contains(&word)
}

/// Derived comparison sugar (`>`, `<=`, `!=`, `>u`, …).
pub fn is_derived_cmp(word: &str) -> bool {
    matches!(word, ">" | "<=" | ">=" | "!=") || WORD_DERIVED.contains(&word)
}

/// Main-language sugar heads that are not core (Phase 5 forms plus older rewrites).
pub fn is_sugar_head(word: &str) -> bool {
    matches!(word, "not" | "cond" | "foldl" | "foldr" | "sort" | "top") || is_derived_cmp(word)
}
