def t08Success (op : Nat) : Bool :=
  op == 80 || op == 98 || (126 ≤ op && op ≤ 129) || (131 ≤ op && op ≤ 134) ||
  (137 ≤ op && op ≤ 138) || (141 ≤ op && op ≤ 142) || (149 ≤ op && op ≤ 153) ||
  (187 ≤ op && op ≤ 254)

/-- Little-endian value of a byte list. -/
def t08LE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * t08LE bs

/-- `skip` counts push data bytes still to be consumed. -/
def t08Go : Nat → List Nat → Nat
  | 0, [] => 2
  | _ + 1, [] => 0
  | skip + 1, _ :: rest => t08Go skip rest
  | 0, op :: rest =>
    if t08Success op then 1
    else if 1 ≤ op && op ≤ 75 then t08Go op rest
    else if op == 76 then
      match rest with
      | a :: r => t08Go (t08LE [a]) r
      | _ => 0
    else if op == 77 then
      match rest with
      | a :: b :: r => t08Go (t08LE [a, b]) r
      | _ => 0
    else if op == 78 then
      match rest with
      | a :: b :: c :: d :: r => t08Go (t08LE [a, b, c, d]) r
      | _ => 0
    else t08Go 0 rest

def t08 (script : List Nat) : Nat := t08Go 0 script
