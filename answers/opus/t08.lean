/-- OP_SUCCESSx opcodes of BIP 342 -/
def t08Success (op : Nat) : Bool :=
  op == 80 || op == 98 || (126 ≤ op && op ≤ 129) || (131 ≤ op && op ≤ 134)
    || (137 ≤ op && op ≤ 138) || (141 ≤ op && op ≤ 142) || (149 ≤ op && op ≤ 153)
    || (187 ≤ op && op ≤ 254)

def t08LE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * t08LE bs

/-- Decode opcode by opcode; `len` is the number of bytes left, `fuel` bounds the number of opcodes. -/
def t08Go : Nat → Nat → List Nat → Nat
  | _, _, [] => 2
  | 0, _, _ :: _ => 2   -- unreachable: every step consumes at least one byte
  | fuel + 1, len, op :: rest =>
    let left := len - 1
    if t08Success op then 1
    else if 1 ≤ op && op ≤ 75 then
      if left < op then 0 else t08Go fuel (left - op) (rest.drop op)
    else if 76 ≤ op && op ≤ 78 then
      let w := if op == 76 then 1 else if op == 77 then 2 else 4
      if left < w then 0
      else
        let n := t08LE (rest.take w)
        if left - w < n then 0
        else t08Go fuel (left - w - n) ((rest.drop w).drop n)
    else t08Go fuel left rest

/-- BIP 342, decoding a tapscript -/
def t08 (script : List Nat) : Nat :=
  t08Go script.length script.length script
