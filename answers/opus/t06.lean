/-- BIP 141, native witness program classification -/
def t06 (spk : List Nat) : Nat :=
  match spk with
  | v :: l :: prog =>
    if !(v == 0 || (0x51 ≤ v && v ≤ 0x60)) then 0
    else if !(2 ≤ l && l ≤ 40) then 0
    else if prog.length != l then 0
    else if v != 0 then 4
    else if l == 20 then 1
    else if l == 32 then 2
    else 3
  | _ => 0
