/-- Signature operations of one script; `prev` is the opcode just before (0 at the start). -/
def t21Count (script : List Nat) : Nat :=
  (script.foldl (fun (st : Nat × Nat) op =>
    let (cnt, prev) := st
    let add :=
      if op == 172 || op == 173 then 1
      else if op == 174 || op == 175 then
        if 81 ≤ prev && prev ≤ 96 then prev - 80 else 20
      else 0
    (cnt + add, op)) (0, 0)).1

/-- BIP 54, limit on signature operations per transaction -/
def t21 (inputs : List (List Nat × List Nat × Option (List Nat))) : Bool :=
  let total := inputs.foldl (fun acc (i : List Nat × List Nat × Option (List Nat)) =>
    acc + t21Count i.1 + t21Count i.2.1 + (match i.2.2 with
      | some r => t21Count r
      | none => 0)) 0
  decide (total ≤ 2500)
