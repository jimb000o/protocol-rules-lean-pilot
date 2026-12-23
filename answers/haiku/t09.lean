-- BIP 342: per-script signature operation budget
def compact09 (n : Nat) : Nat :=
  if n < 253 then 1 else if n ≤ 65535 then 3 else if n ≤ 4294967295 then 5 else 9

def sum09 (l : List Nat) : Nat := l.foldl (· + ·) 0

def t09 (witnessItemSizes : List Nat) (executedSigSizes : List Nat) : Bool :=
  let witnessSize := compact09 witnessItemSizes.length
    + sum09 (witnessItemSizes.map (fun l => compact09 l + l))
  let budget := 50 + witnessSize
  let k := (executedSigSizes.filter (fun s => s != 0)).length
  decide (50 * k ≤ budget)
