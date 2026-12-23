def t12Ceil (a b : Nat) : Nat := (a + b - 1) / b

/-- ZIP 317, conventional fee -/
def t12 (rev : Nat) (v7 : Bool) (txInSize txOutSize legacyInSize pqInSize pqOutputs nJoinSplit nSpendsSapling nOutputsSapling nActionsOrchard nActionsIronwood : Nat) : Nat :=
  let marginalFee := if rev ≥ 2 then 1000 else 5000
  let graceActions := 2
  let inputSize := if rev ≥ 3 then 160 else 150
  let v7Rules := rev ≥ 3 && v7
  let inTerm :=
    if v7Rules then t12Ceil (5 * legacyInSize + pqInSize) 800 else t12Ceil txInSize inputSize
  let outTerm :=
    if v7Rules then t12Ceil (txOutSize + 42 * pqOutputs) 34 else t12Ceil txOutSize 34
  let transparent := max inTerm outTerm
  let sprout := 2 * nJoinSplit
  let sapling := max nSpendsSapling nOutputsSapling
  let ironwood := if rev ≥ 1 then nActionsIronwood else 0
  let logicalActions := transparent + sprout + sapling + nActionsOrchard + ironwood
  marginalFee * max graceActions logicalActions
