/-- ZIP 203, transaction expiry -/
def t13 (nu5 isCoinbase : Bool) (nExpiryHeight blockHeight : Nat) : Bool :=
  if isCoinbase then
    if nu5 then nExpiryHeight == blockHeight
    -- before NU5 a coinbase never expires, but the general maximum has not been removed yet
    else decide (nExpiryHeight ≤ 499999999)
  else
    decide (nExpiryHeight ≤ 499999999) &&
      (nExpiryHeight == 0 || decide (blockHeight ≤ nExpiryHeight))
