-- BIP 112: OP_CHECKSEQUENCEVERIFY
def t03 (top : Option Int) (txVersion nSequence : Nat) : Bool :=
  match top with
  | none => false
  | some t =>
    if t < 0 then false
    else
      let tn := t.toNat
      if tn.testBit 31 then true
      else if decide (txVersion < 2) then false
      else if nSequence.testBit 31 then false
      else if (tn.testBit 22) != (nSequence.testBit 22) then false
      else if decide ((tn &&& 0xffff) > (nSequence &&& 0xffff)) then false
      else true
