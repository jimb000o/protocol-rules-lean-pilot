-- BIP 54: signature operation limit of a non-coinbase transaction (2500)
def sigops21 (prev : Nat) : List Nat → Nat
  | [] => 0
  | op :: rest =>
    let here :=
      if op == 172 || op == 173 then 1
      else if op == 174 || op == 175 then
        (if decide (81 ≤ prev) && decide (prev ≤ 96) then prev - 80 else 20)
      else 0
    here + sigops21 op rest

def t21 (inputs : List (List Nat × List Nat × Option (List Nat))) : Bool :=
  let total := inputs.foldl
    (fun (acc : Nat) (inp : List Nat × List Nat × Option (List Nat)) =>
      acc + sigops21 0 inp.1 + sigops21 0 inp.2.1
        + (match inp.2.2 with
           | some r => sigops21 0 r
           | none => 0))
    0
  decide (total ≤ 2500)
