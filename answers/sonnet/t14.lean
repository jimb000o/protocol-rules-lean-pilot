def t14Digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def t14Num (cs : List Char) : Nat :=
  cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0

def t14 (s : String) : Option Nat :=
  let cs := s.toList
  let whole := cs.takeWhile t14Digit
  if whole.isEmpty then none else
  let frac : Option (List Char) :=
    match cs.drop whole.length with
    | [] => some []
    | '.' :: f =>
      if !f.isEmpty && f.length ≤ 8 && f.all t14Digit then some f else none
    | _ => none
  match frac with
  | none => none
  | some f =>
    let zats := t14Num whole * 100000000 + t14Num f * 10 ^ (8 - f.length)
    if zats ≤ 21000000 * 100000000 then some zats else none
