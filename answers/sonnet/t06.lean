def t06 (spk : List Nat) : Nat :=
  match spk with
  | ver :: len :: prog =>
    if !(ver == 0 || (decide (0x51 ≤ ver) && decide (ver ≤ 0x60))) then 0
    else if len < 2 || len > 40 || prog.length != len then 0
    else if ver != 0 then 4
    else if len == 20 then 1
    else if len == 32 then 2
    else 3
  | _ => 0
