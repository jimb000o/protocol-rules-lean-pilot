/-- BIP 65, OP_CHECKLOCKTIMEVERIFY -/
def t02 (top : Option Int) (nLockTime nSequence : Nat) : Bool :=
  match top with
  | none => false
  | some v =>
    if v < 0 then false
    else
      let n := v.toNat
      if decide (n < 500000000) != decide (nLockTime < 500000000) then false
      else if n > nLockTime then false
      else if nSequence == 0xffffffff then false
      else true
