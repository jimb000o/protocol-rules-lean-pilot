/-- BIP 68, relative lock-time -/
def t04 (txVersion nSequence coinHeight spendHeight coinPrevMTP spendPrevMTP : Nat) : Bool :=
  if txVersion < 2 then true
  else if nSequence.testBit 31 then true
  else
    let n := nSequence &&& 0xffff
    if nSequence.testBit 22 then
      decide (spendPrevMTP ≥ coinPrevMTP + 512 * n)
    else
      decide (spendHeight ≥ coinHeight + n)
