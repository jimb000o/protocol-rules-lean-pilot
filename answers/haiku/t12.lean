-- ZIP 317: conventional fee in zatoshis for revisions 0 to 3
def t12 (rev : Nat) (v7 : Bool) (txInSize txOutSize legacyInSize pqInSize pqOutputs nJoinSplit nSpendsSapling nOutputsSapling nActionsOrchard nActionsIronwood : Nat) : Nat :=
  let marginal := if decide (2 ≤ rev) then 1000 else 5000
  let inSize := if decide (3 ≤ rev) then 160 else 150
  let useV7 := v7 && (rev == 3)
  let ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
  let inTerm := if useV7 then ceilDiv (5 * legacyInSize + pqInSize) 800 else ceilDiv txInSize inSize
  let outTotal := if useV7 then txOutSize + 42 * pqOutputs else txOutSize
  let transparent := max inTerm (ceilDiv outTotal 34)
  let sprout := 2 * nJoinSplit
  let sapling := max nSpendsSapling nOutputsSapling
  let ironwood := if decide (1 ≤ rev) then nActionsIronwood else 0
  let logical := transparent + sprout + sapling + nActionsOrchard + ironwood
  marginal * max 2 logical
