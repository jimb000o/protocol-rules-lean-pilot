def t11SlowStartInterval : Nat := 20000
def t11SlowStartShift : Nat := t11SlowStartInterval / 2
def t11MaxBlockSubsidy : Nat := 1250000000
def t11SlowStartRate : Nat := t11MaxBlockSubsidy / t11SlowStartInterval
def t11Blossom : Nat := 653600
def t11PreHalvingInterval : Nat := 840000
def t11Ratio : Nat := 150 / 75
def t11PostHalvingInterval : Nat := t11PreHalvingInterval * t11Ratio

/-- Used for height ≥ SlowStartInterval only. After Blossom the floor is taken of the exact sum of
    both fractions, brought to the common denominator PostBlossomHalvingInterval. -/
def t11Halving (height : Nat) : Nat :=
  if height < t11Blossom then (height - t11SlowStartShift) / t11PreHalvingInterval
  else ((t11Blossom - t11SlowStartShift) * t11Ratio + (height - t11Blossom)) / t11PostHalvingInterval

/-- floor(a / (d * 2^k)); the guard only avoids computing huge powers (the result is 0 there). -/
def t11DivPow (a d k : Nat) : Nat :=
  if k > a.log2 then 0 else a / (d * 2 ^ k)

/-- ZIP 208, BlockSubsidy(height) -/
def t11 (height : Nat) : Nat :=
  if height < t11SlowStartInterval / 2 then t11SlowStartRate * height
  else if height < t11SlowStartInterval then t11SlowStartRate * (height + 1)
  else if height < t11Blossom then t11DivPow t11MaxBlockSubsidy 1 (t11Halving height)
  else t11DivPow t11MaxBlockSubsidy t11Ratio (t11Halving height)
