-- ZIP 321: amount value, result in zatoshis
def digitsVal14 (w : String) : Option Nat :=
  if w.isEmpty then none
  else if w.toList.all Char.isDigit then
    some (w.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
  else none

def t14 (s : String) : Option Nat :=
  let limit := 2100000000000000
  match s.splitOn "." with
  | [w] =>
    match digitsVal14 w with
    | none => none
    | some wv => if decide (wv * 100000000 ≤ limit) then some (wv * 100000000) else none
  | [w, f] =>
    match digitsVal14 w, digitsVal14 f with
    | some wv, some fv =>
      let total := wv * 100000000 + fv * 10 ^ (8 - f.length)
      if decide (f.length ≤ 8) && decide (total ≤ limit) then some total else none
    | _, _ => none
  | _ => none
