def t11 (height : Nat) : Nat :=
  let slowStartInterval := 20000
  let slowStartShift := slowStartInterval / 2
  let maxSubsidy := 1250000000
  let rate := maxSubsidy / slowStartInterval
  let blossom := 653600
  let preInterval := 840000
  let ratio := 150 / 75
  let postInterval := preInterval * ratio
  if height < slowStartInterval / 2 then rate * height
  else if height < slowStartInterval then rate * (height + 1)
  else if height < blossom then
    maxSubsidy / 2 ^ ((height - slowStartShift) / preInterval)
  else
    -- floor of the sum of the two fractions, over the common denominator `postInterval`
    let halving :=
      ((blossom - slowStartShift) * ratio + (height - blossom)) / postInterval
    -- the quotient is 0 long before 64 halvings; avoids building huge powers
    if halving ≥ 64 then 0 else maxSubsidy / (ratio * 2 ^ halving)
