def t14IsDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def t14Num (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- ZIP 321, amount = 1*DIGIT [ "." 1*8DIGIT ], at most 21000000 ZEC, result in zatoshis -/
def t14 (s : String) : Option Nat :=
  let cs := s.toList
  let whole := cs.takeWhile t14IsDigit
  let rest := cs.dropWhile t14IsDigit
  if whole.isEmpty then none
  else
    let frac : Option (List Char) :=
      match rest with
      | [] => some []
      | '.' :: f =>
        if f.isEmpty || f.length > 8 || !f.all t14IsDigit then none else some f
      | _ => none
    match frac with
    | none => none
    | some f =>
      let z := t14Num whole * 100000000 + t14Num f * 10 ^ (8 - f.length)
      if z ≤ 21000000 * 100000000 then some z else none
