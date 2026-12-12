//! Elaborated-core IR types: the trees after parse/check/specialize that the compiler consumes.
//! Parsing stays in `elaborator::ast`; this package holds only the data and pure helpers.

use std::fmt;

use sexp::{Sexp, deep, quote};

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Nat,
    W32, // 32 bits with no sign: an operation says whether it reads them signed or unsigned
    Bool,
    Array,                      // a handle: a flat array of Nats
    String,                     // a UTF-8 handle: len and get count Unicode scalars, not bytes
    Stream,                     // a CON chain of Nats, ended by ERA
    Lines,                      // a CON chain of Strings, one console line each, ended by ERA
    Fun(Box<Type>, Box<Type>),  // (-> A B)
    Pair(Box<Type>, Box<Type>), // (Pair A B)
    Vec(Index, Box<Type>),      // (Vec n A): n values of type A, stored as (Pair A (Pair A … A))
    // A `(data Name …)` type, with its type arguments: `(List Nat)` is `Adt("List", [Nat])`.
    Adt(String, Vec<Type>),
    // A type parameter, `(? A Type)`, inside the definition or data type that has it.
    Var(String),
    // Inside the type checker only: an unknown type at a use of something generic, which
    // unification solves, as `Term::Meta` is an unknown length. Types are erased, so one left
    // unsolved does no harm.
    Meta(usize),
}

impl Type {
    /// `self` with each type parameter in `params` replaced by the type at the same place in
    /// `args`: the field types of `(List Nat)`'s `Cons` from those of `(data (List A) …)`.
    pub fn subst(&self, params: &[String], args: &[Type]) -> Type {
        match self {
            Type::Var(x) => match params.iter().position(|p| p == x) {
                Some(i) => args[i].clone(),
                None => self.clone(),
            },
            Type::Fun(a, b) => Type::Fun(Box::new(a.subst(params, args)), Box::new(b.subst(params, args))),
            Type::Pair(a, b) => Type::Pair(Box::new(a.subst(params, args)), Box::new(b.subst(params, args))),
            Type::Vec(n, a) => Type::Vec(n.clone(), Box::new(a.subst(params, args))),
            Type::Adt(name, xs) => Type::Adt(name.clone(), xs.iter().map(|x| x.subst(params, args)).collect()),
            _ => self.clone(),
        }
    }
}

/// A top-level `(data Name (Ctor T …) …)`.
#[derive(Clone, Debug, PartialEq)]
pub struct DataDecl {
    pub name: String,
    pub params: Vec<String>, // type parameters: `A` in `(data (List A) …)`
    pub ctors: Vec<Ctor>,
    pub pos: usize,
}

/// One constructor of a data type. Its tag is its index in [`DataDecl::ctors`].
#[derive(Clone, Debug, PartialEq)]
pub struct Ctor {
    pub name: String,
    pub fields: Vec<Type>,
    /// The fields' names, for a `struct`'s constructor; empty for an enum's variant, whose
    /// fields go by position. Only the surface syntax, `show` and file input read them: the
    /// checker and the compiler see a constructor with fields, as for any variant.
    pub field_names: Vec<String>,
}

impl Ctor {
    /// The constructor of a `struct` called `name`, in the core: `Person.mk` (work/struct.md
    /// §2a). A `.wf` program never writes it; it writes `Person { … }`.
    pub fn struct_ctor(name: &str) -> String {
        format!("{name}.mk")
    }
}

impl DataDecl {
    /// Whether this is a `struct`: one constructor, whose fields have names.
    pub fn is_struct(&self) -> bool {
        matches!(self.ctors.as_slice(), [c] if !c.field_names.is_empty())
    }
}

/// Parsed source: data declarations, then definitions.
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub datas: Vec<DataDecl>,
    pub defs: Vec<Def>,
}

impl Module {
    /// The data declaration named `name`, if any.
    pub fn data(&self, name: &str) -> Option<&DataDecl> {
        self.datas.iter().find(|d| d.name == name)
    }

    /// Constructor `name`: its data type and tag index.
    pub fn ctor(&self, name: &str) -> Option<(&DataDecl, usize)> {
        for data in &self.datas {
            if let Some(tag) = data.ctors.iter().position(|c| c.name == name) {
                return Some((data, tag));
            }
        }
        None
    }
}

/// One arm of an ADT `match`: `(Ctor x …)` binders and body.
#[derive(Clone, Debug, PartialEq)]
pub struct AdtArm {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: Expr,
    pub pos: usize,
}

// The length of a vector type: a constant plus a sum of terms. `(+ n m 1)` is the constant 1 and
// the terms n and m. The terms are kept sorted, so lengths that are equal as sums are equal as
// values, and `==` compares them. Every length is at least 1, because there is no `(Vec 0 T)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Index {
    pub constant: u32,
    pub terms: Vec<Term>, // sorted; a term can appear more than once, as in (+ n n)
}

// A term of a length: an implicit parameter, or, inside the type checker only, a metavariable: an
// unknown length that the checker solves by unification.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Var(String),
    Meta(usize),
}

impl Index {
    pub fn new(constant: u32, mut terms: Vec<Term>) -> Index {
        terms.sort();
        Index { constant, terms }
    }

    pub fn lit(n: u32) -> Index {
        Index::new(n, Vec::new())
    }

    pub fn term(t: Term) -> Index {
        Index::new(0, vec![t])
    }

    pub fn plus(&self, other: &Index) -> Index {
        Index::new(self.constant + other.constant, [self.terms.clone(), other.terms.clone()].concat())
    }

    pub fn as_lit(&self) -> Option<u32> {
        self.terms.is_empty().then_some(self.constant)
    }

    // The least value the length can have: each term is a length, so it is at least 1.
    pub fn least(&self) -> u32 {
        self.constant + self.terms.len() as u32
    }

    pub fn has_meta(&self) -> bool {
        self.terms.iter().any(|t| matches!(t, Term::Meta(_)))
    }
}

// An array form. `New` is `(array len)` of zeros, or `(array len fill)`. `Len` and `Pop` take only
// the array. `Set` is `(set array index value)`, the net's one three-operand op.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ArrayForm {
    New,
    Len,
    Get,
    Set,
    Push,
    Pop,
}

impl ArrayForm {
    pub fn symbol(self) -> &'static str {
        match self {
            ArrayForm::New => "array",
            ArrayForm::Len => "len",
            ArrayForm::Get => "get",
            ArrayForm::Set => "set",
            ArrayForm::Push => "push",
            ArrayForm::Pop => "pop",
        }
    }

    pub fn arity(self) -> usize {
        match self {
            ArrayForm::Len | ArrayForm::Pop => 1,
            ArrayForm::New | ArrayForm::Get | ArrayForm::Push => 2,
            ArrayForm::Set => 3,
        }
    }

    pub fn net_symbol(self) -> &'static str {
        match self {
            ArrayForm::New => ".NW",
            ArrayForm::Len => ".LN",
            ArrayForm::Get => ".GT",
            ArrayForm::Set => ".ST",
            ArrayForm::Push => ".PH",
            ArrayForm::Pop => ".PP",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Op {
    Add, // checked: overflow is an error — net `.CA`
    Sub, // checked: `0 - 1` is an error
    Mul, // checked — net `.CM`
    Div, // division by zero is an error, as `0 - 1` is
    Mod,
    Lt,
    Eq,
    Min,
    Max,
    // Bitwise on Nats. A shift uses its count mod 32, as the net's `.SL` / `.SR` do.
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    // Logic on Bools: the net's `.AN` and `.OR`, which short-circuit on the deciding value.
    And,
    Or,
    // Conversions, written `(w32 n)` and `(natu w)`: the net's `.CV`, which keeps the bits. The
    // second operand is a literal of the target type, which the net reads only for its kind.
    ToW32,
    NatU,
    // An operation on W32s whose result depends on how the bits are read, so its spelling says
    // which: `+u`, `<s`, `+%` (`WORD_OPS`). `==`, `&`, `|`, `^` and `<<` don't depend on it, so
    // they are the ops above, on two W32s.
    Word(WordOp, Mode),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum WordOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    Min,
    Max,
    Shr,
}

// How a W32 operation reads its bits. `U` and `S` are checked: a result outside the unsigned or
// signed range is an error. `Wrap` is mod 2^32, the same bits either way.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mode {
    U,
    S,
    Wrap,
}

pub const KEYWORDS: [&str; 64] = [
    "def", "data", "struct", "fn", "let", "pair", "if", "match", "mark", "true", "false", "Nat", "Bool", "Array", "String", "Pair",
    "->", "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "!=", "min", "max", "&", "|", "^", "<<", ">>", "and", "or",
    "not", "array", "len", "get", "set", "push", "pop", "cat", "end", "link", "print", "read", "println", "readln", "Stream",
    "Lines", "sort", "top", "Vec", "vec", "W32", "w32", "natu", "cond", "foldl", "foldr", "else",
];

pub const WORD_OPS: [(&str, WordOp, Mode); 21] = [
    ("+u", WordOp::Add, Mode::U),
    ("+s", WordOp::Add, Mode::S),
    ("+%", WordOp::Add, Mode::Wrap),
    ("-u", WordOp::Sub, Mode::U),
    ("-s", WordOp::Sub, Mode::S),
    ("-%", WordOp::Sub, Mode::Wrap),
    ("*u", WordOp::Mul, Mode::U),
    ("*s", WordOp::Mul, Mode::S),
    ("*%", WordOp::Mul, Mode::Wrap),
    ("/u", WordOp::Div, Mode::U),
    ("/s", WordOp::Div, Mode::S),
    ("%u", WordOp::Mod, Mode::U),
    ("%s", WordOp::Mod, Mode::S),
    ("<u", WordOp::Lt, Mode::U),
    ("<s", WordOp::Lt, Mode::S),
    ("minu", WordOp::Min, Mode::U),
    ("mins", WordOp::Min, Mode::S),
    ("maxu", WordOp::Max, Mode::U),
    ("maxs", WordOp::Max, Mode::S),
    (">>u", WordOp::Shr, Mode::U),
    (">>s", WordOp::Shr, Mode::S),
];

// Comparisons on W32 written with `<u` / `<s`, as `>` and the rest are written with `<`.
pub const WORD_DERIVED: [&str; 6] = [">u", ">s", "<=u", "<=s", ">=u", ">=s"];

// Whether a word starts a special form or an operation rather than naming something.
pub fn is_keyword(word: &str) -> bool {
    KEYWORDS.contains(&word) || WORD_OPS.iter().any(|(sym, ..)| *sym == word) || WORD_DERIVED.contains(&word)
}

// `>`, `<=`, `>=`, `!=` and `not` have no op of their own: the syntax stage writes them with `<`,
// `==` and `== false` (`Parser::derived_op`).
pub const OPS: [(&str, Op); 16] = [
    ("+", Op::Add),
    ("-", Op::Sub),
    ("*", Op::Mul),
    ("/", Op::Div),
    ("%", Op::Mod),
    ("<", Op::Lt),
    ("==", Op::Eq),
    ("min", Op::Min),
    ("max", Op::Max),
    ("&", Op::BitAnd),
    ("|", Op::BitOr),
    ("^", Op::BitXor),
    ("<<", Op::Shl),
    (">>", Op::Shr),
    ("and", Op::And),
    ("or", Op::Or),
];

impl Op {
    /// Surface S-expression spelling (`+`, `-`, …).
    pub fn symbol(self) -> &'static str {
        match self {
            Op::ToW32 => return "w32",
            Op::NatU => return "natu",
            Op::Word(op, mode) => {
                return WORD_OPS.iter().find(|(_, o, m)| (*o, *m) == (op, mode)).map(|(sym, ..)| *sym).unwrap();
            }
            _ => {}
        }
        OPS.iter().find(|(_, op)| *op == self).map(|(sym, _)| *sym).unwrap()
    }

    /// Net IR spelling inside `$()` (runtime `grammar/Net.cf`).
    pub fn net_symbol(self) -> &'static str {
        match self {
            Op::Add => ".CA",
            Op::Sub => ".SB",
            Op::Mul => ".CM",
            Op::Lt => ".LT",
            Op::Eq => ".EQ",
            Op::Min => ".MN",
            Op::Max => ".MX",
            Op::Div => ".DV",
            Op::Mod => ".MD",
            Op::BitAnd | Op::And => ".AN",
            Op::BitOr | Op::Or => ".OR",
            Op::BitXor => ".XR",
            Op::Shl => ".SL",
            Op::Shr => ".SR",
            Op::ToW32 | Op::NatU => ".CV",
            // `U` is the op as on Nat, `S` the same op with the net's sign bit (`-`).
            Op::Word(op, mode) => match (op, mode) {
                (WordOp::Add, Mode::Wrap) => ".AD",
                (WordOp::Sub, Mode::Wrap) => ".SW",
                (WordOp::Mul, Mode::Wrap) => ".ML",
                (_, Mode::Wrap) => unreachable!("only + - * wrap"),
                (WordOp::Add, Mode::U) => ".CA",
                (WordOp::Add, Mode::S) => "-.CA",
                (WordOp::Sub, Mode::U) => ".SB",
                (WordOp::Sub, Mode::S) => "-.SB",
                (WordOp::Mul, Mode::U) => ".CM",
                (WordOp::Mul, Mode::S) => "-.CM",
                (WordOp::Div, Mode::U) => ".DV",
                (WordOp::Div, Mode::S) => "-.DV",
                (WordOp::Mod, Mode::U) => ".MD",
                (WordOp::Mod, Mode::S) => "-.MD",
                (WordOp::Lt, Mode::U) => ".LT",
                (WordOp::Lt, Mode::S) => "-.LT",
                (WordOp::Min, Mode::U) => ".MN",
                (WordOp::Min, Mode::S) => "-.MN",
                (WordOp::Max, Mode::U) => ".MX",
                (WordOp::Max, Mode::S) => "-.MX",
                (WordOp::Shr, Mode::U) => ".SR",
                (WordOp::Shr, Mode::S) => "-.SR",
            },
        }
    }
}

// What a `let` binds: one name, or the two components of a pair.
#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    Name(String),
    Pair(String, String),
}

// An expression, with the byte offset of the S-expression it came from, for error messages.
#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub pos: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    // A variable, a parameter, a local or a definition. When it names a definition with implicit
    // parameters, the type checker freezes the lengths of this use here for specialization:
    // `(insert x v)` with v of length 3 records [3]. Empty until after `check`.
    Var(String, Lengths),
    Nat(u32),
    W32(u32), // `5w`, `-3w`: the bits, which have no sign
    Bool(bool),
    Str(String),                // a UTF-8 literal
    Cat(Box<Expr>, Box<Expr>),  // (cat s s): concatenate two strings
    App(Box<Expr>, Box<Expr>),
    // `(fn (q x T) e)`: the quantity as written, the parameter, its type unless the checker can find it.
    Fn(Written, String, Option<Type>, Box<Expr>),
    // `(let (q x e) body)`: the quantity as written, then what it binds.
    Let(Written, Pattern, Box<Expr>, Box<Expr>),
    Pair(Box<Expr>, Box<Expr>),
    Op(Op, Box<Expr>, Box<Expr>),
    Array(ArrayForm, Vec<Expr>),
    End,                         // empty stream: *
    Link(Box<Expr>, Box<Expr>),  // (link n s): a Nat consed onto a stream
    Print(Box<Expr>, Box<Expr>), // (print n s): console cons, same net as link
    Read(Box<Expr>),             // (read s): (Pair Nat Stream), the next cell
    PrintLn(Box<Expr>, Box<Expr>), // (println text s): one line, then the rest
    ReadLn(Box<Expr>),           // (readln s): (Pair String Lines), the next line
    If(Box<Expr>, Box<Expr>, Box<Expr>), // condition, then, else
    // The value matched, the arms for 0, 1, … in order, and the default's binder and body.
    Match(Box<Expr>, Vec<Expr>, String, Box<Expr>),
    // Match on an ADT: one arm per constructor of the scrutinee's type, in any order.
    MatchAdt(Box<Expr>, Vec<AdtArm>),
    Mark(Sexp, Box<Expr>), // a marker and the expression it is attached to
    Vec(Vec<Expr>),        // (vec e …): a vector of one or more values
    // (sort v): sorts a vector of Nats. The checker freezes the vector's length here; after
    // specialization, `expand::deferred` replaces the form with a sorting network for that length,
    // whose names start with the `String`. The evaluator keeps `SortVec` and sorts with Rust.
    // `None` until after `check`.
    SortVec(Box<Expr>, Option<Index>, String),
    // (top k v): selection network on a vector of Nats. `k` is a source literal; the checker
    // freezes the vector length; deferred expansion uses `sortnet`. Result is `(Vec k Nat)` when
    // k > 1, else a single `Nat`. `None` length until after `check`.
    TopVec(u32, Box<Expr>, Option<Index>, String),
    // (match n (1 e) … (m e)): a match on an implicit length, decided while compiling. The arms
    // are for 1, 2, …, and the last arm binds m, with n = m + the number of other arms.
    MatchLength(String, Vec<Expr>, String, Box<Expr>),
}

/// A binder's quantity as written in the source, such as `"ω"` or `"1"`, or `None` for the
/// default (`work/quantities.md` §5). Kept as text so this tree doesn't depend on the semiring:
/// the checker reads it with `Quantity::parse` for whichever semiring it checks with.
pub type Written = Option<String>;

// The lengths a use of a definition was checked at, one per implicit parameter. Empty until `check`
// freezes them; specialization and deferred `sort` read the fields as plain data.
pub type Lengths = Vec<Index>;

#[derive(Clone, Debug, PartialEq)]
pub struct Def {
    pub name: String,
    pub implicits: Vec<String>, // implicit parameters, `(? n Nat)`: lengths, erased
    pub type_params: Vec<String>, // type parameters, `(? A Type)`: erased, and never copied per type
    pub params: Vec<(String, Type)>,
    // The quantities written on parameters, by parameter name; a parameter not listed has its
    // type's default. Keyed by name rather than parallel to `params`, so passes that drop
    // parameters (`compiler::constants`) can't misalign them.
    pub param_quantities: Vec<(String, String)>,
    // The binders a `DUP` may copy: those whose quantity allows copying, written or by their
    // type's default. Filled by the checker, and by any later pass that binds new names; emit
    // checks every binder it duplicates against it (`work/quantities.md` §2). Empty until `check`.
    pub shared: Vec<String>,
    pub result: Type,
    pub body: Expr,
    pub marks: Vec<Sexp>, // markers on the whole definition, outermost first
    pub pos: usize,
}


// Printing gives back S-expressions that parse to the same tree. Application is printed one
// argument at a time, `((f a) b)`, which shows the currying.

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Nat => f.write_str("Nat"),
            Type::W32 => f.write_str("W32"),
            Type::Bool => f.write_str("Bool"),
            Type::Array => f.write_str("Array"),
            Type::String => f.write_str("String"),
            Type::Stream => f.write_str("Stream"),
            Type::Lines => f.write_str("Lines"),
            Type::Fun(a, b) => write!(f, "(-> {a} {b})"),
            Type::Pair(a, b) => write!(f, "(Pair {a} {b})"),
            Type::Vec(n, a) => write!(f, "(Vec {n} {a})"),
            Type::Adt(name, args) if args.is_empty() => f.write_str(name),
            Type::Adt(name, args) => {
                write!(f, "({name}")?;
                for a in args {
                    write!(f, " {a}")?;
                }
                f.write_str(")")
            }
            Type::Var(x) => f.write_str(x),
            Type::Meta(_) => f.write_str("_"),
        }
    }
}

// `3`, `n`, or `(+ m n 1)`: the terms, then the constant unless it is 0.
impl fmt::Display for Index {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match (self.terms.as_slice(), self.constant) {
            ([], c) => write!(f, "{c}"),
            ([t], 0) => write!(f, "{t}"),
            (terms, c) => {
                f.write_str("(+")?;
                for t in terms {
                    write!(f, " {t}")?;
                }
                if c > 0 {
                    write!(f, " {c}")?;
                }
                f.write_str(")")
            }
        }
    }
}

// A metavariable prints as `?3`. It only appears in the type checker's error messages.
impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Term::Var(x) => f.write_str(x),
            Term::Meta(m) => write!(f, "?{m}"),
        }
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Pattern::Name(x) => f.write_str(x),
            Pattern::Pair(x, y) => write!(f, "({x} {y})"),
        }
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        deep(|| self.fmt_node(f))
    }
}

impl Expr {
    fn fmt_node(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match &self.kind {
            ExprKind::Var(x, _) => f.write_str(x),
            ExprKind::Nat(n) => write!(f, "{n}"),
            ExprKind::W32(bits) => write!(f, "{}w", *bits as i32),
            ExprKind::Bool(b) => write!(f, "{b}"),
            ExprKind::Str(s) => write!(f, "{}", quote(s)),
            ExprKind::Cat(a, b) => write!(f, "(cat {a} {b})"),
            ExprKind::App(g, a) => write!(f, "({g} {a})"),
            ExprKind::Fn(Some(q), x, Some(t), body) => write!(f, "(fn ({q} {x} {t}) {body})"),
            ExprKind::Fn(_, x, Some(t), body) => write!(f, "(fn ({x} {t}) {body})"),
            ExprKind::Fn(_, x, None, body) => write!(f, "(fn {x} {body})"),
            ExprKind::Let(Some(q), p, e, body) => write!(f, "(let ({q} {p} {e}) {body})"),
            ExprKind::Let(None, p, e, body) => write!(f, "(let ({p} {e}) {body})"),
            ExprKind::Pair(a, b) => write!(f, "(pair {a} {b})"),
            ExprKind::Op(op @ (Op::ToW32 | Op::NatU), a, _) => write!(f, "({} {a})", op.symbol()),
            ExprKind::Op(op, a, b) => write!(f, "({} {a} {b})", op.symbol()),
            ExprKind::Array(form, args) => {
                write!(f, "({}", form.symbol())?;
                for a in args {
                    write!(f, " {a}")?;
                }
                write!(f, ")")
            }
            ExprKind::End => f.write_str("(end)"),
            ExprKind::Link(a, s) => write!(f, "(link {a} {s})"),
            ExprKind::Print(n, s) => match &s.kind {
                ExprKind::End => write!(f, "(print {n})"),
                _ => write!(f, "(print {n} {s})"),
            },
            ExprKind::Read(s) => write!(f, "(read {s})"),
            ExprKind::PrintLn(n, s) => match &s.kind {
                ExprKind::End => write!(f, "(println {n})"),
                _ => write!(f, "(println {n} {s})"),
            },
            ExprKind::ReadLn(s) => write!(f, "(readln {s})"),
            ExprKind::If(c, t, e) => write!(f, "(if {c} {t} {e})"),
            ExprKind::Match(e, arms, n, default) => {
                write!(f, "(match {e}")?;
                for (i, arm) in arms.iter().enumerate() {
                    write!(f, " ({i} {arm})")?;
                }
                write!(f, " ({n} {default}))")
            }
            ExprKind::MatchAdt(e, arms) => {
                write!(f, "(match {e}")?;
                for arm in arms {
                    write!(f, " (({}", arm.ctor)?;
                    for b in &arm.binders {
                        write!(f, " {b}")?;
                    }
                    write!(f, ") {})", arm.body)?;
                }
                write!(f, ")")
            }
            ExprKind::Mark(m, e) => write!(f, "(mark {m} {e})"),
            ExprKind::Vec(items) => {
                write!(f, "(vec")?;
                for a in items {
                    write!(f, " {a}")?;
                }
                write!(f, ")")
            }
            ExprKind::SortVec(v, ..) => write!(f, "(sort {v})"),
            ExprKind::TopVec(k, v, ..) => write!(f, "(top {k} {v})"),
            ExprKind::MatchLength(n, arms, m, default) => {
                write!(f, "(match {n}")?;
                for (i, arm) in arms.iter().enumerate() {
                    write!(f, " ({} {arm})", i + 1)?;
                }
                write!(f, " ({m} {default}))")
            }
        }
    }
}

impl fmt::Display for Def {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for m in &self.marks {
            write!(f, "(mark {m} ")?;
        }
        write!(f, "(def ({}", self.name)?;
        for a in &self.type_params {
            write!(f, " (? {a} Type)")?;
        }
        for n in &self.implicits {
            write!(f, " (? {n} Nat)")?;
        }
        for (x, t) in &self.params {
            match self.param_quantities.iter().find(|(y, _)| y == x) {
                Some((_, q)) => write!(f, " ({q} {x} {t})")?,
                None => write!(f, " ({x} {t})")?,
            }
        }
        write!(f, ") {} {})", self.result, self.body)?;
        f.write_str(&")".repeat(self.marks.len()))
    }
}

// Removing markers. Nothing after the type checker reads them, so lowering starts from stripped
// definitions.

impl Def {
    pub fn strip_marks(self) -> Def {
        Def { body: self.body.strip_marks(), marks: Vec::new(), ..self }
    }
}

impl Expr {
    pub fn strip_marks(self) -> Expr {
        deep(|| self.strip_marks_node())
    }

    fn strip_marks_node(self) -> Expr {
        match self.kind {
            ExprKind::Mark(_, e) => e.strip_marks(),
            mut kind => {
                for child in kind.children_mut() {
                    child.replace_with(Expr::strip_marks);
                }
                Expr { kind, pos: self.pos }
            }
        }
    }

    // Replaces self with f(self). f takes the expression by value, so it is moved out first and a
    // placeholder, `(end)`, stands in its place until f returns.
    pub fn replace_with(&mut self, f: impl FnOnce(Expr) -> Expr) {
        let e = std::mem::replace(self, Expr { kind: ExprKind::End, pos: self.pos });
        *self = f(e);
    }
}

impl ExprKind {
    // A variable whose lengths are not recorded yet.
    pub fn var(name: impl Into<String>) -> ExprKind {
        ExprKind::Var(name.into(), Lengths::default())
    }

    // The expressions directly inside this form, in source order. Passes that walk or rebuild a
    // whole program, such as removing markers and specializing, use it for the forms they don't
    // treat specially, so that each pass does not need a case for every form.
    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        match self {
            ExprKind::App(a, b)
            | ExprKind::Let(_, _, a, b)
            | ExprKind::Pair(a, b)
            | ExprKind::Op(_, a, b)
            | ExprKind::Cat(a, b)
            | ExprKind::Link(a, b)
            | ExprKind::Print(a, b)
            | ExprKind::PrintLn(a, b) => vec![a, b],
            ExprKind::Fn(_, _, _, a)
            | ExprKind::Read(a)
            | ExprKind::ReadLn(a)
            | ExprKind::Mark(_, a)
            | ExprKind::SortVec(a, ..)
            | ExprKind::TopVec(_, a, ..) => vec![a],
            ExprKind::If(a, b, c) => vec![a, b, c],
            ExprKind::Match(e, arms, _, default) => std::iter::once(&mut **e).chain(arms).chain([&mut **default]).collect(),
            ExprKind::MatchAdt(e, arms) => {
                std::iter::once(&mut **e).chain(arms.iter_mut().map(|a| &mut a.body)).collect()
            }
            ExprKind::MatchLength(_, arms, _, default) => arms.iter_mut().chain([&mut **default]).collect(),
            ExprKind::Array(_, items) | ExprKind::Vec(items) => items.iter_mut().collect(),
            ExprKind::Var(..) | ExprKind::Nat(_) | ExprKind::W32(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::End => Vec::new(),
        }
    }
}
