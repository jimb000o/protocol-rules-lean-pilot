def t17Votes (bit : Nat) (blocks : List (Nat × Nat)) : Nat :=
  blocks.foldl (fun acc (b : Nat × Nat) =>
    if (b.1 &&& 0xE0000000) == 0x20000000 && (b.1 >>> bit) &&& 1 == 1 then acc + b.2 else acc) 0

/-- BIP 9 state transition from the state of one period to that of the next.
    0 DEFINED, 1 STARTED, 2 LOCKED_IN, 3 ACTIVE, 4 FAILED -/
def t17Next (bit starttime timeout threshold : Nat) (state : Nat)
    (period : Nat × List (Nat × Nat)) : Nat :=
  let mtp := period.1
  match state with
  | 0 => if mtp ≥ timeout then 4 else if mtp ≥ starttime then 1 else 0
  | 1 => if mtp ≥ timeout then 4 else if t17Votes bit period.2 ≥ threshold then 2 else 1
  | 2 => 3
  | s => s

/-- BIP 9, state of the first block after the given periods -/
def t17 (bit starttime timeout threshold : Nat) (periods : List (Nat × List (Nat × Nat))) : Nat :=
  periods.foldl (t17Next bit starttime timeout threshold) 0
