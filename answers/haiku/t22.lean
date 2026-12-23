-- BIP 360: spending a P2MR output; 0 invalid, 1 BIP 342 script, 2 future leaf version
def firstByteIs22 (l : List Nat) (b : Nat) : Bool :=
  match l with
  | x :: _ => x == b
  | [] => false

def t22 (witness : List (List Nat)) : Nat :=
  if decide (witness.length < 2) then 0
  else
    let annex := match witness.getLast? with
      | some l => firstByteIs22 l 0x50
      | none => false
    if witness.length == 2 && annex then 0
    else
      let w := if annex then witness.dropLast else witness
      match w.reverse with
      | c :: _ :: _ =>
        let cl := c.length
        if decide (1 ≤ cl) && (cl - 1) % 32 == 0 && decide ((cl - 1) / 32 ≤ 128) then
          (if ((c.getD 0 0) &&& 1) != 1 then 0
           else if ((c.getD 0 0) &&& 0xfe) == 0xc0 then 1 else 2)
        else 0
      | _ => 0
