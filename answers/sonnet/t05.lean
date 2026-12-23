def t05Insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: t05Insert x ys

/-- GetMedianTimePast of the previous block. -/
def t05Median (prevTimes : List Nat) : Nat :=
  let sorted := (prevTimes.take 11).foldr t05Insert []
  sorted.getD (sorted.length / 2) 0

def t05 (nLockTime height : Nat) (prevTimes : List Nat) (sequences : List Nat) : Bool :=
  if nLockTime == 0 then true
  else
    let cur := if nLockTime < 500000000 then height else t05Median prevTimes
    if nLockTime < cur then true
    else sequences.all (· == 0xffffffff)
