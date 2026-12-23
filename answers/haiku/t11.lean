-- ZIP 208: block subsidy in zatoshis (mainnet constants)
def t11 (height : Nat) : Nat :=
  let maxSub := 1250000000
  let ssi := 20000
  let sss := 10000
  let ssr := maxSub / ssi
  let bah := 653600
  let preHI := 840000
  let postHI := 1680000
  let blossom := decide (bah ≤ height)
  -- Halving: one floor over the whole sum, as in the ZIP's formula, written over a common denominator
  let halving :=
    if blossom then ((bah - sss) * postHI + (height - bah) * preHI) / (preHI * postHI)
    else (height - sss) / preHI
  if decide (height < ssi / 2) then ssr * height
  else if decide (height < ssi) then ssr * (height + 1)
  else if !blossom then maxSub / 2 ^ halving
  else maxSub / (2 * 2 ^ halving)
