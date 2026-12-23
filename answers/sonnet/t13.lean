def t13 (nu5 isCoinbase : Bool) (nExpiryHeight blockHeight : Nat) : Bool :=
  if isCoinbase then
    if nu5 then nExpiryHeight == blockHeight
    else decide (nExpiryHeight ≤ 499999999)
  else
    nExpiryHeight == 0 ||
      (decide (nExpiryHeight ≤ 499999999) && decide (blockHeight ≤ nExpiryHeight))
