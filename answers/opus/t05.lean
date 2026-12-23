def t05Insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: t05Insert x ys

/-- GetMedianTimePast: sort the (up to) 11 newest timestamps, take index count/2. -/
def t05MTP (prevTimes : List Nat) : Nat :=
  let s := (prevTimes.take 11).foldr t05Insert []
  s.getD (s.length / 2) 0

/-- BIP 113: IsFinalTx evaluated with the median time past of the previous block. -/
def t05 (nLockTime height : Nat) (prevTimes : List Nat) (sequences : List Nat) : Bool :=
  if nLockTime == 0 then true
  else if nLockTime < (if nLockTime < 500000000 then height else t05MTP prevTimes) then true
  else sequences.all (· == 0xffffffff)
