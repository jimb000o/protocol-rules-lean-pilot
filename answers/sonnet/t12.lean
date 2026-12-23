def t12Ceil (a b : Nat) : Nat := (a + b - 1) / b

def t12 (rev : Nat) (v7 : Bool) (txInSize txOutSize legacyInSize pqInSize pqOutputs nJoinSplit nSpendsSapling nOutputsSapling nActionsOrchard nActionsIronwood : Nat) : Nat :=
  let marginal := if rev < 2 then 5000 else 1000
  let inStd := if rev < 3 then 150 else 160
  let useV7 := decide (rev ≥ 3) && v7
  let inTerm :=
    if useV7 then t12Ceil (5 * legacyInSize + pqInSize) 800
    else t12Ceil txInSize inStd
  let outSize := if useV7 then txOutSize + 42 * pqOutputs else txOutSize
  let transparent := max inTerm (t12Ceil outSize 34)
  let ironwood := if rev ≥ 1 then nActionsIronwood else 0
  let logical := transparent + 2 * nJoinSplit + max nSpendsSapling nOutputsSapling
    + nActionsOrchard + ironwood
  marginal * max 2 logical
