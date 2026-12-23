-- BIP 65: OP_CHECKLOCKTIMEVERIFY
def t02 (top : Option Int) (nLockTime nSequence : Nat) : Bool :=
  match top with
  | none => false
  | some t =>
    if t < 0 then false
    else if decide (t < 500000000) != decide ((nLockTime : Int) < 500000000) then false
    else if t > (nLockTime : Int) then false
    else if nSequence == 4294967295 then false
    else true
