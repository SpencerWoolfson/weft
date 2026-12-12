//! Ports, values, operations, and definition templates.

macro_rules! newtype {
    ($($name:ident($t:ty);)*) => {$(
        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        #[repr(transparent)]
        pub struct $name(pub $t);
    )*};
}

newtype! {
    Port(u64);
    Addr(u32);    // payload is 32 bits, so u32 (not u64)
    Slot(u64);    // addr * 2 + side (needs 33 bits)
    Level(u32);   // DUP: stratification level      (29-bit ext)
    DefId(u32);   // REF: index into the Book
    Op(u32);      // OPE: op code + stage bit       (29-bit ext)
}

// The Tag enum represents different types of nodes in a graph or network.
// Val carries a 32-bit Value. Its Kind is stored in ext.
// `Comb` is the labelled combinator: label 0 is what used to be CON, and labels 1 and up are DUP
// levels (proposals/done/labelled-combinator.md). Code 5, which DUP used, is unassigned for now.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Tag {
    Var = 0,
    Ref = 1,
    Era = 2,
    Val = 3,
    Comb = 4,
    Ope = 6,
    Swi = 7,
}

// What a port is as an agent: its tag, with `Comb` split by label into the three roles the rules
// tell apart. Label 0 is `Con` (a pair, a call, an argument tuple); a label with `CTOR_BIT` set is
// `Ctor`, a constructor whose tag is the rest of the label (proposals/done/constructor-labels.md); any
// other label is `Dup` (a copier at that level). Equal labels annihilate and different labels
// commute among `Con` and `Dup`; a `Ctor` commutes only with a `Dup` (which copies it), is matched by
// a `SWI`, and meeting anything else is ill-typed. The first eight match the old tags, so tables
// indexed by `agent() as usize` keep their layout, and `Ctor` comes last.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Agent {
    Var,
    Ref,
    Era,
    Val,
    Con,
    Dup,
    Ope,
    Swi,
    Ctor,
}

impl Agent {
    pub const COUNT: usize = 9;
}

// Static child bits (runtime-notes §5, "Fused calls"), in bits 27–28 of a `Comb`'s ext (read them
// with `comb_children`). On a CON (label 0), `CHILD_L` / `CHILD_R` say that the
// node's aux L / aux R slot held a CON principal port when a template or a rule built the node. A slot
// that holds a node port is never overwritten by a link, so the bit stays true, and both runtimes see
// the same thing; a fused call descends into a caller's CON only where the bit is set. Native
// expansion plans set the bits; the text format and `Def` templates never do. `commute` clears them on
// copies, whose slots hold wires. A SWI carries the same two bits in `TableRef::children`, for the CON
// it becomes.
pub const CHILD_L: u32 = 1;
pub const CHILD_R: u32 = 2;
pub const CHILDREN: u32 = CHILD_L | CHILD_R;

// The static child bit for one side.
#[inline]
pub fn child_bit(side: Side) -> u32 {
    match side {
        Side::L => CHILD_L,
        Side::R => CHILD_R,
    }
}

// A `Comb`'s ext: its label in the low 27 bits, and its static child bits in bits 27–28. On a DUP
// (label 1 and up) the child bits say the slot held a DUP when the node was built, so a value meeting
// a DUP tree is copied to every leaf in one interaction ("Fused copies", runtime-notes §5). Two
// `Comb`s annihilate when their labels are equal; the child bits take no part.
pub const LABELS: u32 = 1 << 27; // labels are below this

// Bit 26 of a label marks a constructor (proposals/done/constructor-labels.md, decision 2): the label of
// the constructor with tag t is `CTOR_BIT | t`. DUP levels stay below it.
pub const CTOR_BIT: u32 = 1 << 26;

// Whether a label is a constructor's.
#[inline]
pub fn is_ctor_label(label: u32) -> bool {
    label & CTOR_BIT != 0
}

// The constructor tag in a constructor label.
#[inline]
pub fn ctor_tag(label: u32) -> u32 {
    label & !CTOR_BIT
}

#[inline]
pub fn label(ext: u32) -> u32 {
    ext & (LABELS - 1)
}

#[inline]
pub fn comb_children(ext: u32) -> u32 {
    ext >> 27
}

#[inline]
pub fn comb_ext(label: u32, children: u32) -> u32 {
    assert!(label < LABELS, "a label reached {LABELS}");
    debug_assert!(children & !CHILDREN == 0);
    children << 27 | label
}

// What kind of value a VAL port carries.
// U32 is for constructor tags and counting: a SWI can choose a branch by it.
// Immediate kinds (`I32`, `Bool`, `U32`) store their bits in the port. `Handle` and `String` store
// an index into the runtime's `store::Store`. A `String` is UTF-8 text: `len` counts Unicode
// scalar values (what Rust calls a `char`), not bytes, and `get` indexes the same way.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    I32,
    Bool,
    U32,
    Handle,
    String,
}

impl Kind {
    #[inline]
    pub fn from_code(code: u32) -> Kind {
        match code {
            0 => Kind::I32,
            1 => Kind::Bool,
            2 => Kind::U32,
            3 => Kind::Handle,
            4 => Kind::String,
            _ => panic!("unknown value kind {code}"),
        }
    }

    // Immediate values are just bits. `Handle` and `String` need copy and drop hooks on the store.
    #[inline]
    pub fn is_immediate(self) -> bool {
        matches!(self, Kind::I32 | Kind::Bool | Kind::U32)
    }
}


/// Opaque index into the runtime's handle store. Lives here because `VAL` payloads carry it.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct Handle(u32);

impl Handle {
    pub fn index(self) -> u32 {
        self.0
    }

    pub fn from_index(id: u32) -> Handle {
        Handle(id)
    }
}

/// A handle whose object has refcount 1 for the caller: safe to write in place.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct Unique(Handle);

impl Unique {
    pub fn new(h: Handle) -> Unique {
        Unique(h)
    }

    pub fn handle(self) -> Handle {
        self.0
    }

    pub fn index(self) -> u32 {
        self.0.index()
    }
}

impl From<Unique> for Handle {
    fn from(u: Unique) -> Handle {
        u.0
    }
}

// A VAL port's contents, unpacked. I32 is stored as its two's complement bits, Bool as 0 or 1.
// For `Handle`, `bits` is the object index in the store.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Value {
    pub kind: Kind,
    pub bits: u32,
}

// How a value reads in an error message: as the language writes it, `3`, `5w` or `true`, not the
// `Value { kind: U32, bits: 3 }` that `Debug` gives.
impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.kind {
            Kind::U32 => write!(f, "{}", self.bits),
            Kind::I32 => write!(f, "{}w", self.bits),
            Kind::Bool => write!(f, "{}", self.bits != 0),
            Kind::Handle => write!(f, "array #{}", self.bits),
            Kind::String => write!(f, "string #{}", self.bits),
        }
    }
}

impl Value {
    pub fn i32(n: i32) -> Value {
        Value {
            kind: Kind::I32,
            bits: n as u32,
        }
    }

    pub fn bool(b: bool) -> Value {
        Value {
            kind: Kind::Bool,
            bits: b as u32,
        }
    }

    #[inline]
    pub fn u32(n: u32) -> Value {
        Value {
            kind: Kind::U32,
            bits: n,
        }
    }

    pub fn handle(h: Handle) -> Value {
        Value {
            kind: Kind::Handle,
            bits: h.index(),
        }
    }

    // A live UTF-8 string in the store. In a template, the same kind's bits are an index into
    // `Book::literals` until expansion interns it.
    pub fn string(h: Handle) -> Value {
        Value {
            kind: Kind::String,
            bits: h.index(),
        }
    }

    // When this VAL is an array handle, the live reference it carries.
    pub fn as_handle(self) -> Option<Handle> {
        match self.kind {
            Kind::Handle => Some(Handle::from_index(self.bits)),
            _ => None,
        }
    }

    // When this VAL is a string handle, the live reference it carries.
    pub fn as_string(self) -> Option<Handle> {
        match self.kind {
            Kind::String => Some(Handle::from_index(self.bits)),
            _ => None,
        }
    }

    // Either store kind. `DUP` and `ERA` bump and drop both.
    #[inline]
    pub fn as_stored(self) -> Option<Handle> {
        match self.kind {
            Kind::Handle | Kind::String => Some(Handle::from_index(self.bits)),
            _ => None,
        }
    }
}

// Operations that form an abelian group on the kinds they accept. Only these have an identity and an inverse.
// They work on raw bits, because the bits mean the same thing for every kind they accept.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum GroupOp {
    Add,
    Xor,
}

impl GroupOp {
    // I32 arithmetic is mod 2^32. Plain `+` would panic on overflow in debug builds.
    #[inline]
    pub fn evaluate(self, a: u32, b: u32) -> u32 {
        match self {
            GroupOp::Add => a.wrapping_add(b),
            GroupOp::Xor => a ^ b,
        }
    }

    // If we know the result and one auxiliary port, we can invert the operation to find the other auxiliary port.
    pub fn invert(self, result: u32, known: u32) -> u32 {
        match self {
            GroupOp::Add => result.wrapping_sub(known),
            GroupOp::Xor => result ^ known,
        }
    }

    // If an augilary port is wired to the result we can replace it with the identity.
    // 0 for Add, and 0 (false) for Xor on both I32 and Bool.
    pub fn identity(self) -> u32 {
        match self {
            GroupOp::Add => 0,
            GroupOp::Xor => 0,
        }
    }
}

// Compute subclasses when the high bit is clear. Memory ops use the high bit set (see below).
pub const OP_CLASS_ARITH: u32 = 0;
pub const OP_CLASS_BITS: u32 = 1;
pub const OP_CLASS_CMP: u32 = 2;

// Every operation OPE can perform. Ext layout above the stage bit is one byte. **Most of the
// space is reserved for memory**, not for fast scalar ops:
//
//   bit 7 = 0  compute (fast arith / bits / compare) — half the byte, used sparingly
//     [ 0 | class:2 | signed:1 | op:4 ]
//       class  00 arith  01 bits  10 compare  11 reserved
//       signed 1 = signed/I32 rules, 0 = unsigned/U32 (ignored when irrelevant)
//       op     0..15 inside the class — keep this table small; do not fill it
//
//   bit 7 = 1  memory / native (handles, arrays, …) — the other half, 128 codes
//     [ 1 | op:7 ]
//
// Widening multiply is two compute ops: `MulLo` (low 32, same signed or not) and `MulHi` (high 32,
// signedness matters). Together they keep the full 64-bit product.
//
// Signedness is bit 4 of a compute op, not a property of the value. `$(.MN a b)` leaves the bit
// clear (unsigned); `$(-.MN a b)` sets it. Add, Xor, Eq, And, Or, Shl and MulLo ignore it; the
// checked AddChecked and MulChecked use it to decide what counts as overflow.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Operations {
    Group(GroupOp), // Add (arith), Xor (bits) — kept for invert/identity
    Sub,
    // Checked add and multiply: overflow panics, where `Add` and `MulLo` wrap. The signed bit
    // says which overflow: outside 0..2^32 (unsigned) or outside -2^31..2^31 (signed).
    AddChecked,
    MulChecked,
    // Convert between I32 and U32: the first operand's bits, with the second operand's kind (its
    // bits are ignored). The bits are kept as they are, so it never fails and ignores the signed bit.
    Convert,
    // Subtract mod 2^32. `Sub` is checked; this is the inverse of the wrapping `Add`.
    SubWrap,
    MulLo,
    MulHi,
    Div,
    Mod,
    And,
    Or,
    Shl,
    Shr,
    Min,
    Max,
    Lt,
    Eq,
    // Memory / native. Evaluation needs the store; see `native_operate`.
    ArrayNew,
    ArrayLen,
    ArrayGet,
    ArraySet,
    ArrayPush,
    ArrayPop,
    // Two UTF-8 strings. `len` / `get` / `set` / `push` / `pop` are the array ops, and the
    // operand's kind picks the UTF-8 meaning.
    StringCat,
}

// OPE ext: op code in the high bits, then a static-literal bit, then stage in the low 2 bits
// (0..3; ArraySet needs stage 2). The literal bit means aux L held a VAL when the node was built
// (template / assembler), so OPER can finish in one interaction; commute clears it on copies.
#[inline]
pub fn ope_ext(code: u32, stage: u32) -> u32 {
    ope_ext_lit(code, stage, false)
}

#[inline]
pub fn ope_ext_lit(code: u32, stage: u32, lit: bool) -> u32 {
    debug_assert!(stage < 4);
    debug_assert!(code < 1 << OPE_CODE_BITS, "OPE code {code} wider than its byte");
    code << 3 | (lit as u32) << 2 | stage
}

#[inline]
pub fn ope_code(ext: u32) -> u32 {
    (ext >> 3) & OPE_CODE_MASK
}

#[inline]
pub fn ope_lit(ext: u32) -> bool {
    (ext >> 2) & 1 != 0
}

#[inline]
pub fn ope_stage(ext: u32) -> u32 {
    ext & 3
}

// Node-layout prototype 2b, "imm-in-ext" (`proposals/node-layout.md`): when a non-lit stage-0
// `OPE`'s first operand arrives and is small, pack it into `OPE`'s own spare `ext` bits instead of
// writing a `VAL` into aux L. `code` is documented as one byte (the comment above `OP_CLASS_ARITH`),
// so bits above it (11 through 28, 18 bits) are always zero today; `ope_code`'s mask keeps reading
// the right 8 bits once some of those bits are in use. Bit 11 is the `imm` flag; bits 12-13 pick
// the value's kind (only `I32`, `Bool` and `U32` are eligible — never `Handle` or `String`, which
// need the store's copy/drop hooks, not a bit trick); bits 14-28 (15 bits) hold the value, sign-
// extended back out for `I32`. `commute` must read this instead of aux L when `ope_imm` is set, the
// same way it already treats a stage-1+ `OPE`'s aux L as a stored operand worth eager-copying
// (`CLAUDE.md`, "Fused copies"; A1).
const OPE_CODE_BITS: u32 = 8;
const OPE_CODE_MASK: u32 = (1 << OPE_CODE_BITS) - 1;
const OPE_IMM_BIT: u32 = 1 << 11;
const OPE_IMM_KIND_SHIFT: u32 = 12;
const OPE_IMM_KIND_MASK: u32 = 0b11;
const OPE_IMM_VALUE_SHIFT: u32 = 14;
const OPE_IMM_VALUE_BITS: u32 = 15;
const OPE_IMM_VALUE_MASK: u32 = (1 << OPE_IMM_VALUE_BITS) - 1;

fn imm_kind_code(kind: Kind) -> Option<u32> {
    match kind {
        Kind::I32 => Some(0),
        Kind::Bool => Some(1),
        Kind::U32 => Some(2),
        Kind::Handle | Kind::String => None,
    }
}

fn imm_kind_from_code(code: u32) -> Kind {
    match code {
        0 => Kind::I32,
        1 => Kind::Bool,
        _ => Kind::U32,
    }
}

#[inline]
pub fn ope_imm(ext: u32) -> bool {
    ext & OPE_IMM_BIT != 0
}

// Try to pack `v` into a stage-1 OPE's ext alongside `code`. `None` means `v`'s kind can't go in
// `ext` at all, or its value doesn't fit the 15-bit field — the caller falls back to writing a
// `VAL` into aux L, exactly as it does today.
pub fn ope_ext_imm(code: u32, stage: u32, v: Value) -> Option<u32> {
    let kind_code = imm_kind_code(v.kind)?;
    let fits = if v.kind == Kind::I32 {
        // The low 15 bits round-trip through sign extension only if the value already fits in a
        // signed 15-bit field.
        let signed = v.bits as i32;
        signed == (signed << (32 - OPE_IMM_VALUE_BITS) >> (32 - OPE_IMM_VALUE_BITS))
    } else {
        v.bits <= OPE_IMM_VALUE_MASK
    };
    if !fits {
        return None;
    }
    Some(
        OPE_IMM_BIT
            | (kind_code & OPE_IMM_KIND_MASK) << OPE_IMM_KIND_SHIFT
            | (v.bits & OPE_IMM_VALUE_MASK) << OPE_IMM_VALUE_SHIFT
            | ope_ext(code, stage),
    )
}

// Read back the value `ope_ext_imm` packed. Only meaningful when `ope_imm(ext)` is true.
pub fn ope_imm_value(ext: u32) -> Value {
    let kind = imm_kind_from_code((ext >> OPE_IMM_KIND_SHIFT) & OPE_IMM_KIND_MASK);
    let raw = (ext >> OPE_IMM_VALUE_SHIFT) & OPE_IMM_VALUE_MASK;
    let bits = if kind == Kind::I32 {
        ((raw << (32 - OPE_IMM_VALUE_BITS)) as i32 >> (32 - OPE_IMM_VALUE_BITS)) as u32
    } else {
        raw
    };
    Value { kind, bits }
}

impl Operations {
    // Compute: [0 | class:2 | signed:1 | op:4]. Memory: [1 | op:7].
    pub fn pack_compute(class: u32, signed: bool, op: u32) -> u32 {
        debug_assert!(class <= 2 && op < 16);
        class << 5 | (signed as u32) << 4 | op
    }

    pub fn pack_memory(op: u32) -> u32 {
        debug_assert!(op < 128);
        1 << 7 | op
    }

    #[inline]
    pub fn is_native(self) -> bool {
        matches!(
            self,
            Operations::ArrayNew
                | Operations::ArrayLen
                | Operations::ArrayGet
                | Operations::ArraySet
                | Operations::ArrayPush
                | Operations::ArrayPop
                | Operations::StringCat
        )
    }

    fn compute_class(self) -> u32 {
        match self {
            Operations::Group(GroupOp::Add)
            | Operations::Sub
            | Operations::MulLo
            | Operations::MulHi
            | Operations::Div
            | Operations::Mod
            | Operations::Min
            | Operations::Max
            | Operations::AddChecked
            | Operations::MulChecked
            | Operations::Convert
            | Operations::SubWrap => OP_CLASS_ARITH,
            Operations::Group(GroupOp::Xor)
            | Operations::And
            | Operations::Or
            | Operations::Shl
            | Operations::Shr => OP_CLASS_BITS,
            Operations::Lt | Operations::Eq => OP_CLASS_CMP,
            _ => panic!("memory op has no compute class"),
        }
    }

    // Index inside a compute class (0..15) or memory op (0..127).
    fn op_index(self) -> u32 {
        match self {
            Operations::Group(GroupOp::Add) => 0,
            Operations::Sub => 1,
            Operations::MulLo => 2,
            Operations::MulHi => 3,
            Operations::Div => 4,
            Operations::Mod => 5,
            Operations::Min => 6,
            Operations::Max => 7,
            Operations::AddChecked => 8,
            Operations::MulChecked => 9,
            Operations::Convert => 10,
            Operations::SubWrap => 11,
            Operations::And => 0,
            Operations::Or => 1,
            Operations::Group(GroupOp::Xor) => 2,
            Operations::Shl => 3,
            Operations::Shr => 4,
            Operations::Eq => 0,
            Operations::Lt => 1,
            Operations::ArrayNew => 0,
            Operations::ArrayLen => 1,
            Operations::ArrayGet => 2,
            Operations::ArraySet => 3,
            Operations::ArrayPush => 4,
            Operations::ArrayPop => 5,
            Operations::StringCat => 6,
        }
    }

    // OPE stores this in ext above the stage bit. `code` leaves the signed bit clear.
    #[inline]
    pub fn code(self) -> u32 {
        if self.is_native() {
            Self::pack_memory(self.op_index())
        } else {
            Self::pack_compute(self.compute_class(), false, self.op_index())
        }
    }

    // Same compute op with the signed bit set. Memory ops have no signed bit.
    pub fn code_signed(self) -> u32 {
        assert!(!self.is_native(), "memory ops have no signed bit");
        Self::pack_compute(self.compute_class(), true, self.op_index())
    }

    // Bit 4 of a compute code. Memory codes (bit 7 set) are never signed.
    #[inline]
    pub fn is_signed(code: u32) -> bool {
        code & (1 << 7) == 0 && (code >> 4) & 1 == 1
    }

    #[inline]
    pub fn from_code(code: u32) -> Operations {
        if code & (1 << 7) != 0 {
            return match code & 0x7f {
                0 => Operations::ArrayNew,
                1 => Operations::ArrayLen,
                2 => Operations::ArrayGet,
                3 => Operations::ArraySet,
                4 => Operations::ArrayPush,
                5 => Operations::ArrayPop,
                6 => Operations::StringCat,
                op => panic!("unknown memory op {op}"),
            };
        }
        let class = (code >> 5) & 0x3;
        let op = code & 0x0f;
        match (class, op) {
            (OP_CLASS_ARITH, 0) => Operations::Group(GroupOp::Add),
            (OP_CLASS_ARITH, 1) => Operations::Sub,
            (OP_CLASS_ARITH, 2) => Operations::MulLo,
            (OP_CLASS_ARITH, 3) => Operations::MulHi,
            (OP_CLASS_ARITH, 4) => Operations::Div,
            (OP_CLASS_ARITH, 5) => Operations::Mod,
            (OP_CLASS_ARITH, 6) => Operations::Min,
            (OP_CLASS_ARITH, 7) => Operations::Max,
            (OP_CLASS_ARITH, 8) => Operations::AddChecked,
            (OP_CLASS_ARITH, 9) => Operations::MulChecked,
            (OP_CLASS_ARITH, 10) => Operations::Convert,
            (OP_CLASS_ARITH, 11) => Operations::SubWrap,
            (OP_CLASS_BITS, 0) => Operations::And,
            (OP_CLASS_BITS, 1) => Operations::Or,
            (OP_CLASS_BITS, 2) => Operations::Group(GroupOp::Xor),
            (OP_CLASS_BITS, 3) => Operations::Shl,
            (OP_CLASS_BITS, 4) => Operations::Shr,
            (OP_CLASS_CMP, 0) => Operations::Eq,
            (OP_CLASS_CMP, 1) => Operations::Lt,
            _ => panic!("unknown compute op code {code:#x} (class {class}, op {op})"),
        }
    }

    // The kinds each operation accepts, and the kind it returns. None means ill-typed.
    fn output_kind(self, a: Kind, b: Kind) -> Option<Kind> {
        if self.is_native() {
            return None; // natives go through `native_operate`, not `evaluate`
        }
        match (self, a, b) {
            (
                Operations::Group(GroupOp::Add)
                | Operations::Sub
                | Operations::MulLo
                | Operations::MulHi
                | Operations::Div
                | Operations::Mod
                | Operations::Min
                | Operations::Max
                | Operations::Shl
                | Operations::Shr
                | Operations::AddChecked
                | Operations::MulChecked
                | Operations::SubWrap,
                Kind::I32 | Kind::U32,
                b,
            ) if a == b => Some(a),
            (Operations::Group(GroupOp::Xor) | Operations::And | Operations::Or, x, y)
                if x == y =>
            {
                Some(x)
            }
            (Operations::Lt, Kind::I32 | Kind::U32, b) if a == b => Some(Kind::Bool),
            (Operations::Convert, Kind::I32 | Kind::U32, Kind::I32 | Kind::U32) => Some(b),
            (Operations::Eq, x, y) if x == y && (x.is_immediate() || x == Kind::String) => {
                Some(Kind::Bool)
            }
            _ => None,
        }
    }

    /// When the principal-port operand alone decides the result, return that result and erase the
    /// other input (Spencer, 2026-11-12). Only fires at stage 0, so the deciding value must arrive
    /// on the active side first.
    ///
    /// Only immediate kinds (`I32`, `Bool`, `U32`). A `Handle` or `String` with matching bits would
    /// otherwise be `erase_val`'d and then re-emitted without a bump, dropping the store refcount.
    ///
    /// - `And`: a zero (false, or bit-zero) makes the result zero.
    /// - `Or`: a Bool `true`, or an all-ones bit pattern, makes the result that value.
    /// - `Min` unsigned: a zero is the minimum.
    #[inline]
    pub fn short_circuit(self, signed: bool, first: Value) -> Option<Value> {
        if !first.kind.is_immediate() {
            return None;
        }
        match self {
            Operations::And if first.bits == 0 => Some(first),
            Operations::Or if first.kind == Kind::Bool && first.bits != 0 => Some(first),
            Operations::Or if first.kind != Kind::Bool && first.bits == u32::MAX => Some(first),
            Operations::Min if !signed && first.bits == 0 => Some(first),
            _ => None,
        }
    }

    // If we know both auxiliary ports, we can evaluate the operation.
    // `signed` is the op's bit, read from the code. The values only supply bits and a result kind.
    // `pub` so compile-time pre-reduction can fold known `OPE`s (§6 Compiling #2).
    #[inline]
    pub fn evaluate(self, signed: bool, a: Value, b: Value) -> Value {
        let kind = self
            .output_kind(a.kind, b.kind)
            .unwrap_or_else(|| panic!("ill-typed operands for {self:?}: {a:?}, {b:?}"));
        let bits = match self {
            Operations::Group(g) => g.evaluate(a.bits, b.bits),
            Operations::And => a.bits & b.bits,
            Operations::Or => a.bits | b.bits,
            Operations::Lt if signed => ((a.bits as i32) < (b.bits as i32)) as u32,
            Operations::Lt => (a.bits < b.bits) as u32,
            Operations::Eq => (a.bits == b.bits) as u32,
            Operations::Min if signed => (a.bits as i32).min(b.bits as i32) as u32,
            Operations::Min => a.bits.min(b.bits),
            Operations::Max if signed => (a.bits as i32).max(b.bits as i32) as u32,
            Operations::Max => a.bits.max(b.bits),
            Operations::Shl => a.bits.wrapping_shl(b.bits),
            Operations::Shr if signed => ((a.bits as i32) >> (b.bits & 31)) as u32,
            Operations::Shr => a.bits.wrapping_shr(b.bits),
            // Low half of the 64-bit product; identical for signed and unsigned.
            Operations::MulLo => ((a.bits as u64) * (b.bits as u64)) as u32,
            // High half: signedness matters.
            Operations::MulHi if signed => {
                (((a.bits as i32 as i64) * (b.bits as i32 as i64)) >> 32) as u32
            }
            Operations::MulHi => (((a.bits as u64) * (b.bits as u64)) >> 32) as u32,
            Operations::Convert => a.bits,
            Operations::SubWrap => GroupOp::Add.invert(a.bits, b.bits),
            Operations::AddChecked => {
                let bits = if signed {
                    (a.bits as i32).checked_add(b.bits as i32).map(|s| s as u32)
                } else {
                    a.bits.checked_add(b.bits)
                };
                bits.unwrap_or_else(|| panic!("overflow: {a} + {b}"))
            }
            Operations::MulChecked => {
                let bits = if signed {
                    (a.bits as i32).checked_mul(b.bits as i32).map(|p| p as u32)
                } else {
                    a.bits.checked_mul(b.bits)
                };
                bits.unwrap_or_else(|| panic!("overflow: {a} * {b}"))
            }
            Operations::Sub => {
                let bits = if signed {
                    (a.bits as i32).checked_sub(b.bits as i32).map(|d| d as u32)
                } else {
                    a.bits.checked_sub(b.bits)
                };
                bits.unwrap_or_else(|| panic!("overflow: {a} - {b}"))
            }
            Operations::Div => {
                let bits = if signed {
                    (a.bits as i32).checked_div(b.bits as i32).map(|d| d as u32)
                } else {
                    a.bits.checked_div(b.bits)
                };
                bits.unwrap_or_else(|| panic!("{}: {a} / {b}", if b.bits == 0 { "division by zero" } else { "overflow" }))
            }
            Operations::Mod => {
                let bits = if signed {
                    (a.bits as i32).checked_rem(b.bits as i32).map(|d| d as u32)
                } else {
                    a.bits.checked_rem(b.bits)
                };
                bits.unwrap_or_else(|| panic!("{}: {a} % {b}", if b.bits == 0 { "division by zero" } else { "overflow" }))
            }
            Operations::ArrayNew
            | Operations::ArrayLen
            | Operations::ArrayGet
            | Operations::ArraySet
            | Operations::ArrayPush
            | Operations::ArrayPop
            | Operations::StringCat => unreachable!("natives use native_operate"),
        };
        Value { kind, bits }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Side {
    L,
    R,
}

// Port layout: [ tag: 3 | ext: 29 | payload: 32 ]
const TAG_SHIFT: u32 = 61;
const EXT_SHIFT: u32 = 32;
const EXT_MASK: u64 = (1 << 29) - 1; // 29 ones
const PAYLOAD_MASK: u64 = (1 << 32) - 1; // 32 ones
const BELOW_TAG: u64 = (1 << 61) - 1; // ext + payload together

impl Port {
    #[inline]
    pub fn new(tag: Tag, ext: u32, payload: u32) -> Port {
        debug_assert!(ext as u64 <= EXT_MASK, "ext does not fit in 29 bits");
        Port(((tag as u64) << TAG_SHIFT) | ((ext as u64) << EXT_SHIFT) | payload as u64)
    }

    // A VAR has no ext, so its slot uses all 61 bits below the tag.
    // This is how a 33-bit Slot fits.
    #[inline]
    pub fn var(slot: Slot) -> Port {
        debug_assert!(slot.0 <= BELOW_TAG, "slot does not fit in 61 bits");
        Port(((Tag::Var as u64) << TAG_SHIFT) | slot.0)
    }

    #[inline]
    pub fn tag(self) -> Tag {
        // Rust can't cast an integer to an enum, so match each value. The last arm catches 7 and
        // the unassigned 5 alike, so the match needs no panic branch in the hot loop; a port with
        // tag 5 is ill-typed, which debug builds catch.
        let code = self.0 >> TAG_SHIFT;
        match code {
            0 => Tag::Var,
            1 => Tag::Ref,
            2 => Tag::Era,
            3 => Tag::Val,
            4 => Tag::Comb,
            6 => Tag::Ope,
            _ => {
                debug_assert_eq!(code, 7, "tag 5 is unassigned");
                Tag::Swi
            }
        }
    }

    // The port as an agent: `Comb` split by label into `Con` (label 0), `Ctor` (`CTOR_BIT` set) and
    // `Dup` (any other label). `Agent` numbers its variants like the tag codes, with `Dup` at 5 and
    // `Ctor` at 8, so the agent's code is the tag's code plus 1 for a nonzero label and 3 more for a
    // constructor label: arithmetic, not a second `match`, on every redex.
    #[inline]
    pub fn agent(self) -> Agent {
        let code = (self.0 >> TAG_SHIFT) as u8;
        let comb = code == Tag::Comb as u8;
        let l = label(self.ext());
        let extra = (comb && l != 0) as u8 + 3 * (comb && is_ctor_label(l)) as u8;
        match code + extra {
            0 => Agent::Var,
            1 => Agent::Ref,
            2 => Agent::Era,
            3 => Agent::Val,
            4 => Agent::Con,
            5 => Agent::Dup,
            6 => Agent::Ope,
            7 => Agent::Swi,
            _ => Agent::Ctor,
        }
    }

    // A `Comb` with label 0: a former CON.
    #[inline]
    pub fn is_con(self) -> bool {
        self.tag() == Tag::Comb && label(self.ext()) == 0
    }

    // A `Comb` with a label of 1 or more that is not a constructor's: a former DUP.
    #[inline]
    pub fn is_dup(self) -> bool {
        self.tag() == Tag::Comb && label(self.ext()) != 0 && !is_ctor_label(label(self.ext()))
    }

    // A `Comb` with a constructor label.
    #[inline]
    pub fn is_ctor(self) -> bool {
        self.tag() == Tag::Comb && is_ctor_label(label(self.ext()))
    }

    // A `Comb` port at `addr` with this label and these static child bits.
    #[inline]
    pub fn comb(label: u32, children: u32, addr: u32) -> Port {
        Port::new(Tag::Comb, comb_ext(label, children), addr)
    }

    #[inline]
    pub fn ext(self) -> u32 {
        ((self.0 >> EXT_SHIFT) & EXT_MASK) as u32
    }

    #[inline]
    pub fn payload(self) -> u32 {
        (self.0 & PAYLOAD_MASK) as u32
    }

    #[inline]
    pub fn val(v: Value) -> Port {
        Port::new(Tag::Val, v.kind as u32, v.bits)
    }

    // Only meaningful for VAL.
    #[inline]
    pub fn value(self) -> Value {
        debug_assert!(self.tag() == Tag::Val);
        Value {
            kind: Kind::from_code(self.ext()),
            bits: self.payload(),
        }
    }

    // Only meaningful for VAR.
    #[inline]
    pub fn slot(self) -> Slot {
        debug_assert!(self.tag() == Tag::Var);
        Slot(self.0 & BELOW_TAG)
    }

    // Only meaningful when is_node() is true.
    #[inline]
    pub fn addr(self) -> Addr {
        debug_assert!(self.is_node());
        Addr(self.payload())
    }

    // Binary agents whose payload is a node address.
    #[inline]
    pub fn is_node(self) -> bool {
        matches!(self.tag(), Tag::Comb | Tag::Ope | Tag::Swi)
    }
}

impl Slot {
    // Each node owns two slots, one per aux port.
    #[inline]
    pub fn new(addr: Addr, side: Side) -> Slot {
        Slot(addr.0 as u64 * 2 + side as u64)
    }
}

// A top-level definition, stored as a template. Node addresses and VAR slots in the template count
// from 0. Expansion gives each template node its own address, wherever the allocator finds room.
#[derive(Clone, Debug)]
pub struct Def {
    pub nodes: Vec<(Port, Port)>,   // aux L, aux R for each node
    pub redexes: Vec<(Port, Port)>, // active pairs inside the body
    pub root: Port,                 // meets whatever the REF met
}
#[derive(Clone, Debug, Default)]
pub struct Book {
    pub defs: Vec<Def>,     // indexed by DefId
    pub tables: Vec<Table>, // indexed by `TableRef::table`
    // UTF-8 literals. A template `Kind::String` VAL's payload indexes this table. Expansion
    // interns each one into the store and shares later copies.
    pub literals: Vec<String>,
    /// Native constructors, parallel to `defs`. Empty until [`Book::compile_natives`].
    pub native: Vec<crate::native::NativeDef>,
}

// A dependent REF's table: a SWI on a table expands one of these definitions when a value arrives.
// On value k it expands branch k. When `exact` is false, the last branch is the default, and a k
// past the end goes there along with k itself. When `exact` is true there is no default: k is
// always below the number of branches, and no branch receives it. An `if` and a match on a data
// type's constructors are exact (`?=[…]` in the text format).
//
// `empty_env` says the SWIs on this table pass `*` as their args (`?[…](* r)`): the branches use
// nothing but what the table hands them. A constructor node then reaches its branch as
// CON(payload, r), with no args slot to erase (`dispatch_ctor`, proposals/done/constructor-labels.md).
// The assembler sets it from the text, so copies of a SWI keep it: it belongs to the table.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Table {
    pub branches: Vec<u32>, // DefIds, at least one
    pub exact: bool,
    pub empty_env: bool,
}

// What a SWI's ext says: which table, the static child bits of the CON the SWI becomes (`CHILD_L`,
// `CHILD_R`), and `env_era`, a static bit saying this SWI's args slot holds the `*` its template put
// there. A slot holding a leaf is never written by a link, so the bit stays true; `commute` clears it
// on copies, whose args slot is a wire. Layout: children (2 bits, 27–28) | free (10 bits, 17–26) |
// env_era (bit 16) | table (16 bits). Bits 16–26 held a level offset until offsets were dropped
// (proposals/done/labelled-combinator.md §5).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TableRef {
    pub table: u32,
    pub children: u32,
    pub env_era: bool,
}

impl TableRef {
    pub const TABLES: u32 = 1 << 16; // table ids are below this

    #[inline]
    pub fn ext(self) -> u32 {
        debug_assert!(self.table < Self::TABLES);
        debug_assert!(self.children & !CHILDREN == 0);
        self.children << 27 | (self.env_era as u32) << 16 | self.table
    }

    #[inline]
    pub fn from_ext(ext: u32) -> TableRef {
        TableRef {
            table: ext & (Self::TABLES - 1),
            children: ext >> 27,
            env_era: ext >> 16 & 1 != 0,
        }
    }
}
// Move a non-VAR template port into the heap: template node i is now at `addrs[i]`. Only node
// addresses change; labels and REFs are copied as they are, since there are no level offsets. Each
// runtime handles VARs itself.
#[inline]
pub fn shift(p: Port, addrs: &[Addr]) -> Port {
    if p.is_node() {
        Port::new(p.tag(), p.ext(), addrs[p.payload() as usize].0)
    } else {
        p // ERA, VAL, REF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn port_round_trip() {
        let p = Port::new(Tag::Comb, (1 << 29) - 1, u32::MAX);
        assert_eq!(p.tag(), Tag::Comb);
        assert_eq!(p.ext(), (1 << 29) - 1);
        assert_eq!(p.payload(), u32::MAX);
        // Every label bit set includes `CTOR_BIT`: a constructor.
        assert_eq!(p.agent(), Agent::Ctor);
        assert_eq!(label(p.ext()), LABELS - 1);
        assert_eq!(ctor_tag(label(p.ext())), CTOR_BIT - 1);
        assert_eq!(Port::comb(CTOR_BIT - 1, 0, 0).agent(), Agent::Dup); // the highest level
        assert_eq!(comb_children(p.ext()), CHILDREN);

        // Label 0 is a CON whatever its child bits.
        let c = Port::comb(0, CHILDREN, 7);
        assert!(c.is_con() && !c.is_dup());
        assert_eq!(c.agent(), Agent::Con);

        let s = Slot::new(Addr(u32::MAX), Side::R);
        assert_eq!(Port::var(s).tag(), Tag::Var);
        assert_eq!(Port::var(s).slot(), s);
    }

    #[test]
    fn ope_ext_packs_code_lit_and_stage() {
        let e = ope_ext_lit(0b1010, 2, true);
        assert_eq!(ope_code(e), 0b1010);
        assert!(ope_lit(e));
        assert_eq!(ope_stage(e), 2);
        let plain = ope_ext(0b1010, 1);
        assert!(!ope_lit(plain));
        assert_eq!(ope_stage(plain), 1);
    }

    #[test]
    fn value_round_trip() {
        for v in [
            Value::i32(-7),
            Value::i32(i32::MAX),
            Value::bool(true),
            Value::bool(false),
            Value::handle(Handle::from_index(42)),
        ] {
            assert_eq!(Port::val(v).value(), v);
        }
    }

    #[test]
    fn table_ref_round_trip() {
        for t in [
            TableRef {
                table: 0,
                children: 0,
                env_era: false,
            },
            TableRef {
                table: TableRef::TABLES - 1,
                children: CHILDREN,
                env_era: true,
            },
        ] {
            assert!(t.ext() < 1 << 29);
            assert_eq!(TableRef::from_ext(t.ext()), t);
        }
    }

    #[test]
    fn group_ops_wrap() {
        assert_eq!(GroupOp::Add.evaluate(u32::MAX, 2), 1);
        assert_eq!(GroupOp::Add.invert(1, u32::MAX), 2);
        assert_eq!(GroupOp::Xor.evaluate(0b1100, 0b1010), 0b0110);
        assert_eq!(GroupOp::Xor.invert(0b0110, 0b1010), 0b1100);
    }

    #[test]
    fn sub_is_checked() {
        assert_eq!(
            Operations::Sub.evaluate(false, Value::u32(5), Value::u32(2)),
            Value::u32(3)
        );
        assert_eq!(
            Operations::Sub.evaluate(true, Value::i32(2), Value::i32(5)),
            Value::i32(-3)
        );
        let unsigned_wrap = std::panic::catch_unwind(|| {
            Operations::Sub.evaluate(false, Value::u32(0), Value::u32(1))
        });
        let signed_wrap = std::panic::catch_unwind(|| {
            Operations::Sub.evaluate(true, Value::i32(i32::MIN), Value::i32(1))
        });
        assert!(unsigned_wrap.is_err());
        assert!(signed_wrap.is_err());
    }

    // The same bits overflow or not depending on the signed bit: 2^31 - 1 + 1 fits unsigned but
    // not signed, and u32::MAX + 1 (which is -1 + 1 signed) fits signed but not unsigned.
    #[test]
    fn add_and_mul_checked() {
        let (add, mul) = (Operations::AddChecked, Operations::MulChecked);
        let overflows = |op: Operations, signed: bool, a: u32, b: u32| {
            std::panic::catch_unwind(|| op.evaluate(signed, Value::u32(a), Value::u32(b))).is_err()
        };
        let max_i = i32::MAX as u32;
        assert_eq!(add.evaluate(false, Value::u32(max_i), Value::u32(1)).bits, 1 << 31);
        assert!(overflows(add, true, max_i, 1));
        assert_eq!(add.evaluate(true, Value::u32(u32::MAX), Value::u32(1)).bits, 0);
        assert!(overflows(add, false, u32::MAX, 1));
        assert_eq!(mul.evaluate(false, Value::u32(65_535), Value::u32(65_537)).bits, u32::MAX);
        assert!(overflows(mul, false, 65_536, 65_536));
        assert_eq!(mul.evaluate(true, Value::i32(-3), Value::i32(7)), Value::i32(-21));
        assert!(overflows(mul, true, 1 << 16, 1 << 15));
        // The codes round-trip, with and without the signed bit.
        for op in [add, mul, Operations::Convert, Operations::SubWrap] {
            assert_eq!(Operations::from_code(op.code()), op);
            assert_eq!(Operations::from_code(op.code_signed()), op);
        }
    }

    // Convert keeps the bits and takes the second operand's kind.
    #[test]
    fn convert_keeps_the_bits() {
        let cv = Operations::Convert;
        assert_eq!(cv.evaluate(false, Value::u32(u32::MAX), Value::i32(0)), Value::i32(-1));
        assert_eq!(cv.evaluate(false, Value::i32(-1), Value::u32(0)), Value::u32(u32::MAX));
        assert_eq!(cv.evaluate(false, Value::u32(7), Value::u32(0)), Value::u32(7));
    }

    #[test]
    fn sub_wrap_wraps() {
        let sw = Operations::SubWrap;
        assert_eq!(sw.evaluate(false, Value::i32(0), Value::i32(1)), Value::i32(-1));
        assert_eq!(sw.evaluate(true, Value::i32(i32::MIN), Value::i32(1)), Value::i32(i32::MAX));
    }

    #[test]
    fn signedness_follows_the_op() {
        let all_ones = Value::u32(u32::MAX);
        let zero = Value::u32(0);
        assert_eq!(
            Operations::Lt.evaluate(false, all_ones, zero),
            Value::bool(false)
        );
        assert_eq!(
            Operations::Lt.evaluate(true, all_ones, zero),
            Value::bool(true)
        );
        assert_eq!(Operations::Min.evaluate(false, all_ones, zero).bits, 0);
        assert_eq!(
            Operations::Min.evaluate(true, all_ones, zero).bits,
            u32::MAX
        );
    }

    #[test]
    #[should_panic(expected = "ill-typed operands")]
    fn mismatched_kinds_panic() {
        Operations::Group(GroupOp::Add).evaluate(false, Value::bool(true), Value::i32(1));
    }

    #[test]
    fn short_circuit_skips_stored_kinds() {
        let h0 = Value::handle(Handle::from_index(0));
        let h_max = Value::handle(Handle::from_index(u32::MAX));
        let s0 = Value::string(Handle::from_index(0));
        let s_max = Value::string(Handle::from_index(u32::MAX));
        assert_eq!(Operations::And.short_circuit(false, h0), None);
        assert_eq!(Operations::Min.short_circuit(false, h0), None);
        assert_eq!(Operations::Or.short_circuit(false, h_max), None);
        assert_eq!(Operations::And.short_circuit(false, s0), None);
        assert_eq!(Operations::Or.short_circuit(false, s_max), None);
        assert_eq!(
            Operations::And.short_circuit(false, Value::u32(0)),
            Some(Value::u32(0))
        );
        assert_eq!(
            Operations::Or.short_circuit(false, Value::u32(u32::MAX)),
            Some(Value::u32(u32::MAX))
        );
    }
}
