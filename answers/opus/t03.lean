/-- BIP 112, OP_CHECKSEQUENCEVERIFY -/
def t03 (top : Option Int) (txVersion nSequence : Nat) : Bool :=
  match top with
  | none => false
  | some v =>
    if v < 0 then false
    else
      let n := v.toNat
      if n.testBit 31 then true
      else if txVersion < 2 then false
      else if nSequence.testBit 31 then false
      else if n.testBit 22 != nSequence.testBit 22 then false
      else if (n &&& 0xffff) > (nSequence &&& 0xffff) then false
      else true
