/-- A shortest-form positive integer: non-empty, top bit clear, and a leading
null byte only when the following byte has its top bit set. -/
def t01Int (v : List Nat) : Bool :=
  match v with
  | [] => false
  | 0 :: next :: _ => decide (next ≥ 0x80)
  | [0] => false
  | b :: _ => decide (b < 0x80)

def t01 (sig : List Nat) : Bool :=
  let n := sig.length
  if n < 9 || n > 73 then false else
  match sig with
  | 0x30 :: total :: 0x02 :: rlen :: rest =>
    let r := rest.take rlen
    if total != n - 3 || r.length != rlen then false else
    match rest.drop rlen with
    | 0x02 :: slen :: rest2 =>
      -- after S there is exactly the sighash byte
      rest2.length == slen + 1 && t01Int r && t01Int (rest2.take slen)
    | _ => false
  | _ => false
