-- BIP 141: witness program classification of a scriptPubKey
def t06 (spk : List Nat) : Nat :=
  match spk with
  | v :: l :: prog =>
    let isVer := v == 0 || (decide (81 ≤ v) && decide (v ≤ 96))
    let lenOk := decide (2 ≤ l) && decide (l ≤ 40) && prog.length == l
    if isVer && lenOk then
      if v == 0 then
        (if l == 20 then 1 else if l == 32 then 2 else 3)
      else 4
    else 0
  | _ => 0
