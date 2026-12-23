def t09CompactSize (n : Nat) : Nat :=
  if n < 253 then 1 else if n ≤ 65535 then 3 else if n ≤ 4294967295 then 5 else 9

/-- BIP 342, signature operation budget -/
def t09 (witnessItemSizes : List Nat) (executedSigSizes : List Nat) : Bool :=
  let witSize := witnessItemSizes.foldl (fun acc n => acc + t09CompactSize n + n)
    (t09CompactSize witnessItemSizes.length)
  let budget := 50 + witSize
  -- the budget only ever decreases, so it is below zero at some point iff it is at the end
  decide (50 * (executedSigSizes.filter (· != 0)).length ≤ budget)
