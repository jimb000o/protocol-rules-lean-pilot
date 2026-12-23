/-- Sigops of one script; `prev` is the preceding opcode in that script. -/
def t21Count : Option Nat → List Nat → Nat
  | _, [] => 0
  | prev, op :: rest =>
    let here :=
      if op == 172 || op == 173 then 1
      else if op == 174 || op == 175 then
        match prev with
        | some p => if 81 ≤ p && p ≤ 96 then p - 80 else 20
        | none => 20
      else 0
    here + t21Count (some op) rest

def t21 (inputs : List (List Nat × List Nat × Option (List Nat))) : Bool :=
  let total := inputs.foldl (fun acc (scriptSig, spk, redeem) =>
    acc + t21Count none scriptSig + t21Count none spk + t21Count none (redeem.getD [])) 0
  decide (total ≤ 2500)
