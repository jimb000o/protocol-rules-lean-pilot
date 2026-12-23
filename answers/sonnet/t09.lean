def t09CompactSize (n : Nat) : Nat :=
  if n < 253 then 1 else if n ≤ 65535 then 3 else if n ≤ 4294967295 then 5 else 9

def t09 (witnessItemSizes : List Nat) (executedSigSizes : List Nat) : Bool :=
  let size := witnessItemSizes.foldl (fun acc s => acc + t09CompactSize s + s)
    (t09CompactSize witnessItemSizes.length)
  let used := 50 * (executedSigSizes.filter (· != 0)).length
  decide (used ≤ 50 + size)
