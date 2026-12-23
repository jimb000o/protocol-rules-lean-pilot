def t02 (top : Option Int) (nLockTime nSequence : Nat) : Bool :=
  match top with
  | none => false
  | some v =>
    if v < 0 then false
    else if decide (v < 500000000) != decide (nLockTime < 500000000) then false
    else if v > (nLockTime : Int) then false
    else nSequence != 0xffffffff
