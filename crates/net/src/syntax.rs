//! The text format: parsing, assembling into a `Book`, and printing.
//!
//! The grammar is specified in `grammar/Net.cf` (LBNF; check it with `bnfc --check`). The parser
//! below follows it rule for rule, and each parsing function names the rule it implements.

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::{
    Addr, Book, Def, GroupOp, Kind, Operations, Port, Side, Slot, Table, TableRef, Tag, Value,
    CTOR_BIT, comb_ext, ctor_tag, is_ctor_label, label, ope_code, ope_ext_lit, ope_stage,
};

// The syntax tree, one variant per grammar rule for Tree.
#[derive(Clone, Debug, PartialEq)]
pub enum Tree {
    Era,
    Var(String),
    Val(Value),
    Str(String), // UTF-8 literal; assembly turns it into a Kind::String index in Book::literals
    Ref(String),
    Con(Box<Tree>, Box<Tree>),
    Dup(u32, Box<Tree>, Box<Tree>),                    // level
    Ctor(u32, Box<Tree>, Box<Tree>),                   // constructor tag (`<t a b>`)
    Ope(Operations, bool, bool, Box<Tree>, Box<Tree>), // signed bit, then stage 1
    Swi(Vec<String>, bool, Box<Tree>, Box<Tree>),      // a dependent REF: branch names, exact
}

#[derive(Clone, Debug, PartialEq)]
pub struct Definition {
    pub name: String,
    pub root: Tree,
    pub redexes: Vec<(Tree, Tree)>,
}

#[derive(Debug, PartialEq)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

/// Closed `$()` alphabet: `.` + two caps (nets use three-letter caps; ops use two).
const OPS: [(&str, Operations); 26] = [
    (".AD", Operations::Group(GroupOp::Add)),
    (".SB", Operations::Sub),
    (".ML", Operations::MulLo),
    (".MH", Operations::MulHi),
    (".DV", Operations::Div),
    (".MD", Operations::Mod),
    (".AN", Operations::And),
    (".OR", Operations::Or),
    (".XR", Operations::Group(GroupOp::Xor)),
    (".SL", Operations::Shl),
    (".SR", Operations::Shr),
    (".LT", Operations::Lt),
    (".EQ", Operations::Eq),
    (".MN", Operations::Min),
    (".MX", Operations::Max),
    (".CA", Operations::AddChecked),
    (".CM", Operations::MulChecked),
    (".CV", Operations::Convert),
    (".SW", Operations::SubWrap),
    (".NW", Operations::ArrayNew),
    (".LN", Operations::ArrayLen),
    (".GT", Operations::ArrayGet),
    (".ST", Operations::ArraySet),
    (".PH", Operations::ArrayPush),
    (".PP", Operations::ArrayPop),
    (".UC", Operations::StringCat),
];

/// Build a right spine `(p1 (p2 (… pn)…))` for a multi-wire entry `[p1 p2 … pn]`.
fn ports_root(ports: &[String]) -> Result<Tree, Error> {
    let mut iter = ports.iter().rev();
    let Some(last) = iter.next() else {
        return Err(Error("expected at least one port in `[…]`".into()));
    };
    let mut root = Tree::Var(last.clone());
    for p in iter {
        root = Tree::Con(Box::new(Tree::Var(p.clone())), Box::new(root));
    }
    Ok(root)
}

fn is_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '-'
}

pub fn parse(src: &str) -> Result<Vec<Definition>, Error> {
    Parser { src, pos: 0 }.book()
}

struct Parser<'a> {
    src: &'a str,
    pos: usize, // byte offset into src
}

impl<'a> Parser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) {
        if let Some(c) = self.peek() {
            self.pos += c.len_utf8();
        }
    }

    // Skip whitespace and `//` comments.
    fn skip(&mut self) {
        loop {
            let trimmed = self.rest().trim_start();
            self.pos = self.src.len() - trimmed.len();
            if !trimmed.starts_with("//") {
                return;
            }
            self.pos += trimmed.find('\n').unwrap_or(trimmed.len());
        }
    }

    fn error<T>(&self, msg: impl fmt::Display) -> Result<T, Error> {
        let before = &self.src[..self.pos];
        let line = before.matches('\n').count() + 1;
        let col = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
        Err(Error(format!("{line}:{col}: {msg}")))
    }

    fn expect(&mut self, s: &str) -> Result<(), Error> {
        self.skip();
        if self.rest().starts_with(s) {
            self.pos += s.len();
            Ok(())
        } else {
            self.error(format!("expected `{s}`"))
        }
    }

    // Book ::= [Def]
    fn book(&mut self) -> Result<Vec<Definition>, Error> {
        let mut defs = Vec::new();
        loop {
            self.skip();
            if self.peek().is_none() {
                return Ok(defs);
            }
            defs.push(self.def()?);
        }
    }

    // Def ::= RefName ("[" [Name] "]" "=" | "=" Tree) [Redex]
    // Redex ::= "&"? Tree "~" Tree
    fn def(&mut self) -> Result<Definition, Error> {
        self.skip();
        if self.peek() != Some('@') {
            return self.error("expected a definition, `@name = ...`");
        }
        let name = self.ref_name()?;
        self.skip();
        let root = if self.peek() == Some('[') {
            self.bump();
            let mut ports = Vec::new();
            loop {
                self.skip();
                if self.peek() == Some(']') {
                    self.bump();
                    break;
                }
                if !self.peek().is_some_and(is_name_start) {
                    return self.error("expected a port name or `]`");
                }
                let p = self.name()?;
                if ports.iter().any(|q| q == &p) {
                    return self.error(format!("duplicate port `{p}`"));
                }
                // Port names must not collide with definition recursion targets: checked at assemble
                // against `@` defs; here just collect.
                ports.push(p);
            }
            self.expect("=")?;
            ports_root(&ports)?
        } else {
            self.expect("=")?;
            self.tree()?
        };
        let mut redexes = Vec::new();
        loop {
            self.skip();
            // EOF or a fresh `@name =` / `@name [` ends this definition. A body line
            // `@f ~ (a r)` is a redex whose left tree is a REF, not a new def — look ahead.
            if self.peek().is_none() || self.starts_new_def() {
                return Ok(Definition {
                    name,
                    root,
                    redexes,
                });
            }
            if self.peek() == Some('&') {
                self.bump(); // optional legacy `&`
            }
            let a = self.tree()?;
            self.expect("~")?;
            redexes.push((a, self.tree()?));
        }
    }

    // True when the next tokens are `@name` then `=` or `[` (a definition head), not `@name ~`.
    fn starts_new_def(&self) -> bool {
        let mut p = Parser {
            src: self.src,
            pos: self.pos,
        };
        p.skip();
        if p.peek() != Some('@') {
            return false;
        }
        if p.ref_name().is_err() {
            return false;
        }
        p.skip();
        matches!(p.peek(), Some('=') | Some('['))
    }

    // Tree ::= "*" | Name | ValLit | RefName | "(" Tree Tree ")" | "{" Level Tree Tree "}"
    //        | "<" Integer Tree Tree ">" | "$" "(" Sign Op Stage Tree Tree ")"
    //        | "?" "[" [RefName] "]" "(" Tree Tree ")"
    fn tree(&mut self) -> Result<Tree, Error> {
        self.skip();
        match self.peek() {
            Some('*') => {
                self.bump();
                Ok(Tree::Era)
            }
            Some('#') => Ok(Tree::Val(self.val_lit()?)),
            Some('"') => Ok(Tree::Str(self.str_lit()?)),
            Some('@') => Ok(Tree::Ref(self.ref_name()?)),
            Some('(') => {
                self.bump();
                let (a, b) = self.pair()?;
                self.expect(")")?;
                Ok(Tree::Con(a, b))
            }
            Some('{') => {
                self.bump();
                let level = self.level()?;
                let (a, b) = self.pair()?;
                self.expect("}")?;
                Ok(Tree::Dup(level, a, b))
            }
            Some('<') => {
                self.bump();
                self.skip();
                let start = self.pos;
                let tag = self.integer()?;
                if tag >= CTOR_BIT {
                    self.pos = start;
                    return self.error(format!("constructor tags must be below 2^26, not {tag}"));
                }
                let (a, b) = self.pair()?;
                self.expect(">")?;
                Ok(Tree::Ctor(tag, a, b))
            }
            Some('$') => {
                self.bump();
                self.expect("(")?;
                let signed = self.sign();
                let op = self.op()?;
                let stage1 = self.stage();
                let (a, b) = self.pair()?;
                self.expect(")")?;
                Ok(Tree::Ope(op, signed, stage1, a, b))
            }
            // TSwi: "?" Exact "[" [RefName] "]" "(" Tree Tree ")"
            Some('?') => {
                self.bump();
                let exact = self.exact();
                self.expect("[")?;
                let branches = self.ref_names()?;
                self.expect("(")?;
                let (a, b) = self.pair()?;
                self.expect(")")?;
                Ok(Tree::Swi(branches, exact, a, b))
            }
            Some(c) if is_name_start(c) => Ok(Tree::Var(self.name()?)),
            Some(c) => self.error(format!("unexpected `{c}`")),
            None => self.error("unexpected end of input"),
        }
    }

    // [RefName] "]", where the list is nonempty and has no separator
    fn ref_names(&mut self) -> Result<Vec<String>, Error> {
        let mut names = Vec::new();
        loop {
            self.skip();
            match self.peek() {
                Some('@') => names.push(self.ref_name()?),
                Some(']') if names.is_empty() => {
                    return self.error("a table needs at least one definition");
                }
                Some(']') => {
                    self.bump();
                    return Ok(names);
                }
                _ => return self.error("expected `@name` or `]`"),
            }
        }
    }

    fn pair(&mut self) -> Result<(Box<Tree>, Box<Tree>), Error> {
        let a = self.tree()?;
        Ok((Box::new(a), Box::new(self.tree()?)))
    }

    // Level ::= ε | Integer. An omitted level means 1. Level 0 is reserved for CON, which becomes
    // label 0 of the merged combinator (proposals/done/labelled-combinator.md, decision 2), so `{0 …}` is
    // rejected.
    fn level(&mut self) -> Result<u32, Error> {
        self.skip();
        if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
            return Ok(1);
        }
        let start = self.pos;
        let level = self.integer()?;
        if level == 0 {
            self.pos = start; // report the error at the `0`
            return self.error("DUP levels start at 1: level 0 is reserved for CON");
        }
        // Labels from CTOR_BIT up are constructors, so a level there would turn the DUP into one.
        if level >= CTOR_BIT {
            self.pos = start;
            return self.error(format!("DUP levels must be below 2^26, not {level}: higher labels are constructors"));
        }
        Ok(level)
    }

    // Sign ::= ε | "-"   The "-" sets the op's signed bit.
    fn sign(&mut self) -> bool {
        self.skip();
        let signed = self.peek() == Some('-');
        if signed {
            self.bump();
        }
        signed
    }

    // Op ::= ".AD" | ".SB" | …  (closed two-letter alphabet)
    fn op(&mut self) -> Result<Operations, Error> {
        self.skip();
        for (sym, op) in OPS {
            if self.rest().starts_with(sym) {
                self.pos += sym.len();
                return Ok(op);
            }
        }
        self.error("expected an op `.AD` `.SB` `.ML` … `.PH` `.PP` `.UC`")
    }

    // Stage ::= ε | "'"
    fn stage(&mut self) -> bool {
        self.skip();
        let stage1 = self.peek() == Some('\'');
        if stage1 {
            self.bump();
        }
        stage1
    }

    // Exact ::= ε | "="
    fn exact(&mut self) -> bool {
        self.skip();
        let exact = self.peek() == Some('=');
        if exact {
            self.bump();
        }
        exact
    }

    // Integer ::= digit+, limited to what fits in the 29-bit ext of a DUP level.
    fn integer(&mut self) -> Result<u32, Error> {
        let start = self.pos;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.bump();
        }
        if self.pos == start {
            return self.error("expected a number");
        }
        match self.src[start..self.pos].parse::<u32>() {
            Ok(n) if n < 1 << 29 => Ok(n),
            _ => self.error("number too large: levels must be below 2^29"),
        }
    }

    // Name ::= (letter | '_') (letter | digit | '_' | '.' | '-')*
    fn name(&mut self) -> Result<String, Error> {
        if !self.peek().is_some_and(is_name_start) {
            return self.error("expected a name");
        }
        let start = self.pos;
        while self.peek().is_some_and(is_name_char) {
            self.bump();
        }
        Ok(self.src[start..self.pos].to_string())
    }

    // RefName ::= '@' Name, with no space after the '@'
    fn ref_name(&mut self) -> Result<String, Error> {
        self.expect("@")?;
        self.name()
    }

    // ValLit ::= '#' ('-'? digit+ 'u'? | "true" | "false"), with no space after the '#'
    fn val_lit(&mut self) -> Result<Value, Error> {
        self.expect("#")?;
        for (word, b) in [("true", true), ("false", false)] {
            let after = self.rest().strip_prefix(word);
            if after.is_some_and(|rest| !rest.starts_with(is_name_char)) {
                self.pos += word.len();
                return Ok(Value::bool(b));
            }
        }
        let start = self.pos;
        if self.peek() == Some('-') {
            self.bump();
        }
        let digits = self.pos;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.bump();
        }
        if self.pos == digits {
            return self.error("expected digits, `true` or `false` after `#`");
        }
        let text = &self.src[start..self.pos];
        let unsigned = self.peek() == Some('u');
        if unsigned {
            self.bump();
        }
        if self.peek().is_some_and(is_name_char) {
            return self.error("unexpected character in number");
        }
        if unsigned {
            text.parse::<u32>()
                .map(Value::u32)
                .or_else(|_| self.error(format!("#{text}u does not fit in a U32")))
        } else {
            text.parse::<i32>()
                .map(Value::i32)
                .or_else(|_| self.error(format!("#{text} does not fit in an I32")))
        }
    }

    // StrLit. Escapes: \\ \" \n \t \u{hex}. The hex form is one Unicode scalar, so a surrogate is rejected.
    fn str_lit(&mut self) -> Result<String, Error> {
        self.expect("\"")?;
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return self.error("this string is never closed"),
                Some('"') => {
                    self.bump();
                    return Ok(out);
                }
                Some('\n') => return self.error("a string cannot contain a raw newline"),
                Some('\\') => {
                    self.bump();
                    match self.peek() {
                        Some('\\') => out.push('\\'),
                        Some('"') => out.push('"'),
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            self.bump();
                            self.expect("{")?;
                            let start = self.pos;
                            while self.peek().is_some_and(|c| c.is_ascii_hexdigit()) {
                                self.bump();
                            }
                            let hex = &self.src[start..self.pos];
                            self.expect("}")?;
                            if hex.is_empty() {
                                return self.error("\\u{} needs hex digits");
                            }
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| Error("bad hex in \\u{}".into()))?;
                            let Some(ch) = char::from_u32(code) else {
                                return self.error("\\u{} is not a Unicode scalar");
                            };
                            out.push(ch);
                            continue;
                        }
                        Some(c) => return self.error(format!("unknown string escape `\\{c}`")),
                        None => return self.error("a string escape is cut off"),
                    }
                    self.bump();
                }
                Some(c) => {
                    out.push(c);
                    self.bump();
                }
            }
        }
    }
}

// A parsed and assembled program: the Book, and each definition's name, indexed by DefId.
#[derive(Clone, Debug)]
pub struct Program {
    pub book: Book,
    pub names: Vec<String>,
}

impl Program {
    pub fn id(&self, name: &str) -> Option<u32> {
        self.names.iter().position(|n| n == name).map(|i| i as u32)
    }

    // Print definition `id` in the text format.
    pub fn show_def(&self, id: u32) -> String {
        let def = &self.book.defs[id as usize];
        let mut p = Printer::new(def, &self.names, &self.book.tables, &self.book.literals);
        let root = p.port(def.root, None);
        // Print `[p q] =` when the root is a spine of variables (multi-wire entry).
        // A CON-spine of free ports prints as `@f [a b] =`. When two spine slots are the same
        // wire (identity), both get one name; the parser rejects duplicate port names, so fall
        // back to the tree form `@f = (a a)`.
        let mut out = if let Some(ports) = spine_port_names(def, &root) {
            let mut seen = HashSet::new();
            if ports.iter().all(|p| seen.insert(p.as_str())) {
                format!("@{} [{}] =", self.names[id as usize], ports.join(" "))
            } else {
                format!("@{} = {}", self.names[id as usize], root)
            }
        } else {
            format!("@{} = {}", self.names[id as usize], root)
        };
        let mut lefts = Vec::new();
        let mut rights = Vec::new();
        for &(a, b) in &def.redexes {
            lefts.push(p.port(a, None));
            rights.push(p.port(b, None));
        }
        let width = lefts.iter().map(|s| s.len()).max().unwrap_or(0);
        for (a, b) in lefts.iter().zip(&rights) {
            out += &format!("\n  {a:<width$} ~ {b}");
        }
        out
    }

    // Print every definition, one blank line apart.
    pub fn show_book(&self) -> String {
        let defs: Vec<String> = (0..self.names.len() as u32)
            .map(|id| self.show_def(id))
            .collect();
        defs.join("\n\n") + "\n"
    }

    // Print the tree rooted at `root` after reduction, reading nodes from either runtime's heap.
    pub fn readback(&self, view: &impl View, root: Port) -> String {
        let mut printer = Printer::new(view, &self.names, &self.book.tables, &self.book.literals);
        printer.data = true;
        printer.port(root, None)
    }
}

/// If `root` text is a CON-spine of bare names, return those port names for `[…]` printing.
fn spine_port_names(def: &Def, root_text: &str) -> Option<Vec<String>> {
    // Cheap path: parse the printed root only when it looks like `(a (b c))` / `a`.
    let _ = def;
    parse_spine_names(root_text)
}

fn parse_spine_names(s: &str) -> Option<Vec<String>> {
    let s = s.trim();
    if is_plain_name(s) {
        return Some(vec![s.to_string()]);
    }
    // (left right) with right a spine
    if !s.starts_with('(') || !s.ends_with(')') {
        return None;
    }
    let inner = &s[1..s.len() - 1];
    let (left, right) = split_top_tree(inner)?;
    if !is_plain_name(left) {
        return None;
    }
    let mut ports = vec![left.to_string()];
    ports.extend(parse_spine_names(right)?);
    Some(ports)
}

fn is_plain_name(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if is_name_start(c) => chars.all(is_name_char),
        _ => false,
    }
}

fn split_top_tree(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            ' ' if depth == 0 => {
                let left = s[..i].trim();
                let right = s[i + 1..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, right));
                }
            }
            _ => {}
        }
    }
    None
}

pub fn assemble(defs: &[Definition]) -> Result<Program, Error> {
    let mut ids = HashMap::new();
    for (i, d) in defs.iter().enumerate() {
        if ids.insert(d.name.as_str(), i as u32).is_some() {
            return Err(Error(format!("@{} is defined twice", d.name)));
        }
    }
    // Boundary port names must not be definition names (no recursion on ports).
    for d in defs {
        if let Some(ports) = tree_port_spine(&d.root) {
            for p in ports {
                if ids.contains_key(p) {
                    return Err(Error(format!(
                        "port `{p}` collides with @{p}: free ports are not definitions"
                    )));
                }
            }
        }
    }
    let mut tables = Tables::default();
    let mut book = Book::default();
    for d in defs {
        book.defs
            .push(Builder::new(&ids, &mut tables, &mut book.literals, d).build()?);
    }
    book.tables = tables.list;
    Ok(Program {
        book,
        names: defs.iter().map(|d| d.name.clone()).collect(),
    })
}

fn tree_port_spine(t: &Tree) -> Option<Vec<&str>> {
    match t {
        Tree::Var(x) => Some(vec![x.as_str()]),
        Tree::Con(a, b) => {
            let Tree::Var(x) = a.as_ref() else {
                return None;
            };
            let mut v = vec![x.as_str()];
            v.extend(tree_port_spine(b)?);
            Some(v)
        }
        _ => None,
    }
}

// The tables of a whole book. A table that appears more than once is stored once.
#[derive(Default)]
struct Tables {
    list: Vec<Table>,
    ids: HashMap<Table, u32>, // index into `list`
}

impl Tables {
    fn id(&mut self, table: Table) -> u32 {
        let next = self.list.len() as u32;
        *self.ids.entry(table.clone()).or_insert_with(|| {
            self.list.push(table);
            next
        })
    }
}

// Where an assembled port is stored: a template node's aux slot, or a free position
// (the root, or one side of a redex).
#[derive(Clone, Copy)]
enum Place {
    Slot(Slot),
    Root,
    Redex(usize, Side),
}

fn placeholder() -> Port {
    Port::new(Tag::Era, 0, 0)
}

// Turns one Definition into a Def template. Nodes are numbered in the order they appear,
// root first, then each redex left to right.
struct Builder<'a> {
    ids: &'a HashMap<&'a str, u32>,
    tables: &'a mut Tables,
    literals: &'a mut Vec<String>,
    def: &'a Definition,
    nodes: Vec<(Port, Port)>,
    root: Port,
    redexes: Vec<(Port, Port)>,
    open: HashMap<&'a str, Place>, // variables seen once, waiting for their second occurrence
    closed: HashSet<&'a str>,      // variables seen twice
}

impl<'a> Builder<'a> {
    fn new(
        ids: &'a HashMap<&'a str, u32>,
        tables: &'a mut Tables,
        literals: &'a mut Vec<String>,
        def: &'a Definition,
    ) -> Builder<'a> {
        Builder {
            ids,
            tables,
            literals,
            def,
            nodes: Vec::new(),
            root: placeholder(),
            redexes: Vec::new(),
            open: HashMap::new(),
            closed: HashSet::new(),
        }
    }

    // One object per distinct literal in the book. The payload is an index into `Book::literals`.
    fn literal(&mut self, text: &str) -> u32 {
        if let Some(i) = self.literals.iter().position(|s| s == text) {
            return i as u32;
        }
        let i = self.literals.len() as u32;
        self.literals.push(text.to_string());
        i
    }

    fn err(&self, msg: impl fmt::Display) -> Error {
        Error(format!("in @{}: {msg}", self.def.name))
    }

    fn build(mut self) -> Result<Def, Error> {
        let def = self.def;
        self.tree(&def.root, Place::Root)?;
        for (i, (a, b)) in def.redexes.iter().enumerate() {
            self.redexes.push((placeholder(), placeholder()));
            self.tree(a, Place::Redex(i, Side::L))?;
            self.tree(b, Place::Redex(i, Side::R))?;
        }
        if let Some(name) = self.open.keys().min() {
            return Err(self.err(format!("variable `{name}` is used only once")));
        }
        Ok(Def {
            nodes: self.nodes,
            redexes: self.redexes,
            root: self.root,
        })
    }

    fn set(&mut self, place: Place, p: Port) {
        match place {
            Place::Slot(s) => {
                let node = &mut self.nodes[(s.0 / 2) as usize];
                if s.0 % 2 == 0 { node.0 = p } else { node.1 = p }
            }
            Place::Root => self.root = p,
            Place::Redex(i, Side::L) => self.redexes[i].0 = p,
            Place::Redex(i, Side::R) => self.redexes[i].1 = p,
        }
    }

    // Assemble `tree` and store its port at `at`.
    fn tree(&mut self, tree: &'a Tree, at: Place) -> Result<(), Error> {
        let port = match tree {
            Tree::Era => Port::new(Tag::Era, 0, 0),
            Tree::Val(v) => Port::val(*v),
            Tree::Str(text) => Port::val(Value {
                kind: Kind::String,
                bits: self.literal(text),
            }),
            // A REF's ext is unused (there are no level offsets) and always 0.
            Tree::Ref(name) => Port::new(Tag::Ref, 0, self.def_id(name)?),
            Tree::Var(name) => return self.var(name, at),
            // `(a b)` is the labelled combinator with label 0, and `{ℓ a b}` the one with label ℓ.
            Tree::Con(a, b) => self.node(Tag::Comb, comb_ext(0, 0), a, b)?,
            Tree::Dup(level, a, b) => self.node(Tag::Comb, comb_ext(*level, 0), a, b)?,
            Tree::Ctor(tag, a, b) => self.node(Tag::Comb, comb_ext(CTOR_BIT | *tag, 0), a, b)?,
            Tree::Ope(op, signed, stage1, a, b) => {
                let code = if *signed { op.code_signed() } else { op.code() };
                // Stage-0 with a VAL in aux L: static literal bit for one-shot OPER (Spencer, 2026-11-13).
                let lit = !*stage1 && matches!(a.as_ref(), Tree::Val(_));
                self.node(Tag::Ope, ope_ext_lit(code, *stage1 as u32, lit), a, b)?
            }
            Tree::Swi(names, exact, a, b) => {
                let branches = names
                    .iter()
                    .map(|name| self.def_id(name))
                    .collect::<Result<_, _>>()?;
                // Args of `*`: the branches take nothing but what the table hands them.
                let empty_env = matches!(a.as_ref(), Tree::Era);
                let table = self.tables.id(Table { branches, exact: *exact, empty_env });
                if table >= TableRef::TABLES {
                    return Err(self.err(format!("too many tables: at most {}", TableRef::TABLES)));
                }
                let t = TableRef { table, children: 0, env_era: empty_env };
                self.node(Tag::Swi, t.ext(), a, b)?
            }
        };
        self.set(at, port);
        Ok(())
    }

    fn def_id(&self, name: &str) -> Result<u32, Error> {
        self.ids
            .get(name)
            .copied()
            .ok_or_else(|| self.err(format!("@{name} is not defined")))
    }

    fn node(&mut self, tag: Tag, ext: u32, a: &'a Tree, b: &'a Tree) -> Result<Port, Error> {
        let addr = Addr(self.nodes.len() as u32);
        self.nodes.push((placeholder(), placeholder()));
        self.tree(a, Place::Slot(Slot::new(addr, Side::L)))?;
        self.tree(b, Place::Slot(Slot::new(addr, Side::R)))?;
        Ok(Port::new(tag, ext, addr.0))
    }

    // The first occurrence of a variable is remembered. The second wires the two places together.
    fn var(&mut self, name: &'a str, at: Place) -> Result<(), Error> {
        if self.closed.contains(name) {
            return Err(self.err(format!("variable `{name}` is used more than twice")));
        }
        let Some(other) = self.open.remove(name) else {
            self.open.insert(name, at);
            return Ok(());
        };
        self.closed.insert(name);
        match (at, other) {
            (Place::Slot(a), Place::Slot(b)) => {
                self.set(Place::Slot(a), Port::var(b));
                self.set(Place::Slot(b), Port::var(a));
            }
            // A wire from a node slot to the root or a redex side. The slot holds a VAR to itself
            // until expansion links the free side, which overwrites it.
            (Place::Slot(s), free) | (free, Place::Slot(s)) => {
                self.set(Place::Slot(s), Port::var(s));
                self.set(free, Port::var(s));
            }
            _ => {
                return Err(self.err(format!(
                    "variable `{name}` joins two top-level positions, which isn't supported yet"
                )));
            }
        }
        Ok(())
    }
}

// Quote a string the way the parser reads it back.
pub fn quote_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn show_value(v: Value, literals: &[String]) -> String {
    match v.kind {
        Kind::I32 => format!("#{}", v.bits as i32),
        Kind::U32 => format!("#{}u", v.bits),
        Kind::Bool => format!("#{}", v.bits != 0),
        // Handles are not in the text format yet; readback shows the object index.
        Kind::Handle => format!("#h{}", v.bits),
        // A template indexes `literals`. A live net overrides this through `View::utf8`.
        Kind::String => literals
            .get(v.bits as usize)
            .map(|s| quote_string(s))
            .unwrap_or_else(|| format!("#s{}", v.bits)),
    }
}

// a, b, ..., z, a1, b1, ...
fn wire_name(n: usize) -> String {
    let letter = (b'a' + (n % 26) as u8) as char;
    if n < 26 {
        letter.to_string()
    } else {
        format!("{letter}{}", n / 26)
    }
}

// Where the printer reads nodes from: a Def template, or either runtime's heap.
pub trait View {
    // The port in an aux slot.
    fn get(&self, slot: Slot) -> Port;
    // Which wire a VAR belongs to. Both ends of a wire must give the same key, so they print with
    // the same name. `here` is the slot holding the VAR, or None at the root or a redex side.
    fn wire_key(&self, var: Port, here: Option<Slot>) -> (u64, u64);
    // The UTF-8 text of a live string handle, when this view is a heap. Templates return None
    // and the printer uses the book's literal table instead.
    fn utf8(&self, _index: u32) -> Option<String> {
        None
    }
    // The contents of a live array handle, when this view is a heap. Templates return None.
    fn array(&self, _index: u32) -> Option<Vec<u32>> {
        None
    }
}

// Templates and the single-threaded runtime store a wire as two VARs pointing at each other's slots.
// A free position and a slot holding a VAR to itself are the two ends of the same wire.
pub fn slot_pair_key(var: Port, here: Option<Slot>) -> (u64, u64) {
    let s = var.slot().0;
    let t = here.map_or(s, |h| h.0);
    (s.min(t), s.max(t))
}

impl View for Def {
    fn get(&self, slot: Slot) -> Port {
        let (l, r) = self.nodes[(slot.0 / 2) as usize];
        if slot.0.is_multiple_of(2) { l } else { r }
    }

    fn wire_key(&self, var: Port, here: Option<Slot>) -> (u64, u64) {
        slot_pair_key(var, here)
    }
}

// Turns ports back into text. Wires are named in the order they are first printed.
struct Printer<'a, V: View> {
    view: &'a V,
    names: &'a [String],
    tables: &'a [Table],
    literals: &'a [String],
    wires: HashMap<(u64, u64), String>,
    seen: HashSet<u32>, // nodes already printed, so a cycle can't loop forever
    // Reading back a result: print a constructor node as the tagged pair the reference evaluator
    // prints, `(#t f)` for one field and `(#t (a b))` for more (proposals/done/constructor-labels.md,
    // decision 5), instead of `<t a b>`.
    data: bool,
}

impl<'a, V: View> Printer<'a, V> {
    fn new(view: &'a V, names: &'a [String], tables: &'a [Table], literals: &'a [String]) -> Self {
        Printer {
            view,
            names,
            tables,
            literals,
            wires: HashMap::new(),
            seen: HashSet::new(),
            data: false,
        }
    }

    fn name(&self, id: u32) -> &str {
        self.names.get(id as usize).map_or("?", |n| n.as_str())
    }

    fn reference(&self, id: u32) -> String {
        format!("@{}", self.name(id))
    }

    // Print port `p`, stored at slot `here`, or at a free position when `here` is None.
    fn port(&mut self, p: Port, here: Option<Slot>) -> String {
        match p.tag() {
            Tag::Var => {
                let n = self.wires.len();
                let key = self.view.wire_key(p, here);
                self.wires
                    .entry(key)
                    .or_insert_with(|| wire_name(n))
                    .clone()
            }
            Tag::Era => "*".to_string(),
            Tag::Val => match p.value().kind {
                Kind::String => self
                    .view
                    .utf8(p.payload())
                    .map(|s| quote_string(&s))
                    .unwrap_or_else(|| show_value(p.value(), self.literals)),
                _ => show_value(p.value(), self.literals),
            },
            Tag::Ref => {
                // A REF's ext is unused and always 0.
                debug_assert_eq!(p.ext(), 0, "a REF with a nonzero ext can't be printed");
                self.reference(p.payload())
            }
            tag => {
                if !self.seen.insert(p.addr().0) {
                    return "<cycle>".to_string();
                }
                let (l, r) = (Slot::new(p.addr(), Side::L), Slot::new(p.addr(), Side::R));
                let a = self.port(self.view.get(l), Some(l));
                let b = self.port(self.view.get(r), Some(r));
                match tag {
                    // Label 0 prints as a CON and a constructor label as `<t a b>`. Any other label prints
                    // as a DUP, always with its level: `{a b}` would parse back as level 1.
                    Tag::Comb if label(p.ext()) == 0 => format!("({a} {b})"),
                    Tag::Comb if is_ctor_label(label(p.ext())) => {
                        let tag = ctor_tag(label(p.ext()));
                        if !self.data {
                            format!("<{tag} {a} {b}>")
                        } else if b == "*" {
                            format!("(#{tag}u {a})")
                        } else {
                            format!("(#{tag}u ({a} {b}))")
                        }
                    }
                    Tag::Comb => format!("{{{} {a} {b}}}", label(p.ext())),
                    Tag::Ope => {
                        let code = ope_code(p.ext());
                        let op = Operations::from_code(code);
                        let sym = OPS.iter().find(|(_, o)| *o == op).map_or("?", |(s, _)| *s);
                        let sign = if Operations::is_signed(code) { "-" } else { "" };
                        let stage = if ope_stage(p.ext()) >= 1 {
                            "'"
                        } else {
                            ""
                        };
                        format!("$({sign}{sym}{stage} {a} {b})")
                    }
                    _ => {
                        let t = TableRef::from_ext(p.ext());
                        let table = self.tables.get(t.table as usize);
                        let branches = table.map_or(&[][..], |t| &t.branches);
                        let exact = if table.is_some_and(|t| t.exact) { "=" } else { "" };
                        let names: Vec<String> =
                            branches.iter().map(|&id| self.reference(id)).collect();
                        format!("?{exact}[{}]({a} {b})", names.join(" "))
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIB: &str = include_str!("../../runtime/programs/fib.ic");

    fn program(src: &str) -> Program {
        assemble(&parse(src).unwrap()).unwrap()
    }


    fn error(src: &str) -> String {
        match parse(src).and_then(|defs| assemble(&defs)) {
            Err(e) => e.0,
            Ok(_) => panic!("expected an error for {src:?}"),
        }
    }

    fn root(src: &str) -> Result<Tree, Error> {
        parse(&format!("@main = {src}")).map(|defs| defs[0].root.clone())
    }

    #[test]
    fn numbers() {
        assert_eq!(root("#5"), Ok(Tree::Val(Value::i32(5))));
        assert_eq!(root("#-5"), Ok(Tree::Val(Value::i32(-5))));
        assert_eq!(root("#-2147483648"), Ok(Tree::Val(Value::i32(i32::MIN))));
        assert_eq!(root("#4294967295u"), Ok(Tree::Val(Value::u32(u32::MAX))));
        assert_eq!(root("#true"), Ok(Tree::Val(Value::bool(true))));
        assert_eq!(root("#false"), Ok(Tree::Val(Value::bool(false))));
        for bad in [
            "#2147483648",
            "#-1u",
            "#4294967296u",
            "#5x",
            "# 5",
            "#truex",
            "#",
        ] {
            assert!(root(bad).is_err(), "{bad} should not parse");
        }
    }

    #[test]
    fn every_agent() {
        let defs = parse("@main = (* {3 a b}) & a ~ $(.LT ' #1 c) & b ~ ?[@main](c *) // comment")
            .unwrap();
        let var = |s: &str| Box::new(Tree::Var(s.to_string()));
        assert_eq!(
            defs,
            vec![Definition {
                name: "main".to_string(),
                root: Tree::Con(
                    Box::new(Tree::Era),
                    Box::new(Tree::Dup(3, var("a"), var("b")))
                ),
                redexes: vec![
                    (
                        Tree::Var("a".into()),
                        Tree::Ope(
                            Operations::Lt,
                            false,
                            true,
                            Box::new(Tree::Val(Value::i32(1))),
                            var("c")
                        )
                    ),
                    (
                        Tree::Var("b".into()),
                        Tree::Swi(vec!["main".into()], false, var("c"), Box::new(Tree::Era))
                    ),
                ],
            }]
        );
    }

    #[test]
    fn errors() {
        assert!(error("@main = (a").contains("1:11: unexpected end of input"));
        assert!(error("@main = (a a)\n  & b ~ ]").contains("2:9: unexpected `]`"));
        assert!(error("main = *").contains("1:1: expected a definition"));
        assert!(error("@main = $(~ a b)").contains("expected an op"));
        assert!(error("@main = {536870912 a a}").contains("below 2^29"));
        assert!(error("@main = a").contains("in @main: variable `a` is used only once"));
        assert!(error("@main = (a a) & a ~ *").contains("used more than twice"));
        assert!(error("@main = a & a ~ *").contains("two top-level positions"));
        assert!(error("@main = @nope").contains("@nope is not defined"));
        assert!(error("@f = *\n@f = *").contains("@f is defined twice"));
    }

    // `<t a b>` is a constructor node: label `CTOR_BIT | t`; it prints back the same way.
    #[test]
    fn constructor_nodes_round_trip() {
        let src = "@main = (a b) & <1 a <0 #2u *>> ~ b";
        let printed = program(src).show_book();
        assert!(printed.contains("<1 "), "{printed}");
        assert_eq!(program(&printed).show_book(), printed);
        let book = program(src).book;
        let ctor = book.defs[0].nodes.iter().flat_map(|&(l, r)| [l, r]).find(|p| p.is_ctor());
        assert!(ctor.is_some(), "no constructor port in {printed}");
        assert!(error("@main = (a b) & <67108864 a *> ~ b").contains("constructor tags must be below 2^26"));
    }

    // An omitted level means 1, the printer always writes it, and level 0 is reserved for CON.
    #[test]
    fn omitted_level_means_one() {
        let printed = program("@main = (a b) & {a b} ~ #3u").show_book();
        assert!(printed.contains("{1 a b}"), "{printed}");
        assert_eq!(
            program("@main = (a b) & {1 a b} ~ #3u").show_book(),
            printed
        );
        assert!(error("@main = (a b) & {0 a b} ~ #3u").contains("1:18: DUP levels start at 1"));
    }

    // Labels from CTOR_BIT (2^26) up are constructors. A level there used to turn the DUP into a
    // constructor silently, and a release build printed a wrong answer (`work/pipeline-audit.md`
    // §3.2); from 2^27 an assertion panicked instead of a parse error.
    #[test]
    fn levels_stop_below_the_constructor_labels() {
        let highest = program("@main = (a b) & {67108863 a b} ~ #3u").show_book();
        assert!(highest.contains("{67108863 a b}"), "{highest}");
        for level in [67108864u32, 134217728] {
            let e = error(&format!("@main = (a b) & {{{level} a b}} ~ #3u"));
            assert!(e.contains("1:18: DUP levels must be below 2^26"), "{level}: {e}");
        }
    }

    #[test]
    fn printing_round_trips() {
        let printed = program(TABLES).show_book();
        assert_eq!(program(&printed).show_book(), printed);
        let printed = program(FIB).show_book();
        assert_eq!(program(&printed).show_book(), printed);
        assert!(
            printed.contains("@main [a] =")
                && printed.contains("#10u ~ ?[@fib_0 @fib_1 @fib_n](* a)"),
            "{printed}"
        );
    }

    // A dependent REF on a table: 0 and 1 have their own branches, and @many is the default.
    const TABLES: &str = "
        @main [a b] =
          #10u ~ ?[@zero @one @many](* a)
          #3u ~ ?[@zero @one @many](* b)
        @zero = (* #0u)
        @one  = (* #1u)
        @many = (n (* n))
    ";

    #[test]
    fn tables() {
        let var = |s: &str| Box::new(Tree::Var(s.to_string()));
        assert_eq!(
            root("?[@f @g](x y)"),
            Ok(Tree::Swi(vec!["f".into(), "g".into()], false, var("x"), var("y")))
        );
        assert_eq!(
            root("? [ @f ] (x y)"),
            Ok(Tree::Swi(vec!["f".into()], false, var("x"), var("y")))
        );
        assert_eq!(
            root("?=[@f @g](x y)"),
            Ok(Tree::Swi(vec!["f".into(), "g".into()], true, var("x"), var("y")))
        );

        // Both uses share one table, and the printer names its branches.
        let program = program(TABLES);
        assert_eq!(
            program.book.tables,
            vec![Table {
                branches: vec![1, 2, 3],
                exact: false,
                empty_env: true, // both SWIs pass `*` as their args
            }]
        );
        let printed = program.show_book();
        assert!(printed.contains("?[@zero @one @many](* a)"), "{printed}");
        assert!(printed.contains("?[@zero @one @many](* b)"), "{printed}");
        assert!(printed.contains("#10u"), "{printed}");
        assert!(printed.contains("#3u"), "{printed}");
    }

    #[test]
    fn table_errors() {
        assert!(error("@main = ?[](a a)").contains("a table needs at least one definition"));
        assert!(error("@main = ?[x](a a)").contains("expected `@name` or `]`"));
        assert!(error("@main = ?[@main (a a)").contains("1:17: expected `@name` or `]`"));
        assert!(error("@main = ?[@nope](a a)").contains("@nope is not defined"));
        // There are no level offsets, so `+k` is a syntax error.
        assert!(error("@main = ?[@main]+2(a a)").contains("1:17: expected `(`"));
        assert!(error("@main = (@main+2 a) & a ~ *").contains("1:15: unexpected `+`"));
        assert!(error("@main = ?(a a)").contains("1:10: expected `[`"));
    }



}
