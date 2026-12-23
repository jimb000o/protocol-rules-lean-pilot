-- ZIP 203: nExpiryHeight validity
def t13 (nu5 isCoinbase : Bool) (nExpiryHeight blockHeight : Nat) : Bool :=
  if isCoinbase then
    (if nu5 then nExpiryHeight == blockHeight else true)
  else decide (nExpiryHeight ≤ 499999999)
