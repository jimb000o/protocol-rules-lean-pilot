-- BIP 68: relative lock-time of one input
def t04 (txVersion nSequence coinHeight spendHeight coinPrevMTP spendPrevMTP : Nat) : Bool :=
  if decide (txVersion < 2) then true
  else if nSequence.testBit 31 then true
  else
    let v := nSequence &&& 0xffff
    if v == 0 then true
    else if nSequence.testBit 22 then decide (coinPrevMTP + 512 * v ≤ spendPrevMTP)
    else decide (coinHeight + v ≤ spendHeight)
