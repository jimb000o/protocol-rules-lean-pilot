/- ZIP 208: the supply cap of 21 million ZEC -/
def halving (h : Nat) : Nat :=
  if h < 653600 then (h - 10000) / 840000 else (2 * (653600 - 10000) + (h - 653600)) / 1680000
def subsidy (h : Nat) : Nat :=
  if h < 10000 then 62500 * h
  else if h < 20000 then 62500 * (h + 1)
  else if h < 653600 then 1250000000 / 2 ^ halving h
  else 1250000000 / (2 * 2 ^ halving h)
/-- everything paid out in the blocks below height `n` -/
def supply : Nat → Nat
  | 0 => 0
  | n + 1 => supply n + subsidy n

-- PROOF

theorem p2 : ∀ n : Nat, supply n ≤ 21000000 * 100000000 := by
  sorry
