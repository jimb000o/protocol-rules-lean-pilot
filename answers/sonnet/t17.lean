def t17Signals (bit nVersion : Nat) : Bool :=
  (nVersion &&& 0xE0000000) == 0x20000000 && ((nVersion >>> bit) &&& 1) == 1

/-- State of the period following one with state `state`, last-block MTP and blocks. -/
def t17Step (bit starttime timeout threshold : Nat) (state : Nat)
    (period : Nat × List (Nat × Nat)) : Nat :=
  let (mtp, blocks) := period
  match state with
  | 0 => if mtp ≥ timeout then 4 else if mtp ≥ starttime then 1 else 0
  | 1 =>
    if mtp ≥ timeout then 4 else
    let count := blocks.foldl (fun c b => if t17Signals bit b.1 then c + b.2 else c) 0
    if count ≥ threshold then 2 else 1
  | 2 => 3
  | s => s

def t17 (bit starttime timeout threshold : Nat) (periods : List (Nat × List (Nat × Nat))) : Nat :=
  periods.foldl (t17Step bit starttime timeout threshold) 0
