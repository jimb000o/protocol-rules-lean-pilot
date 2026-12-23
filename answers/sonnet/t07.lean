def t07Sig (sig : List Nat) : Bool :=
  if sig.length == 64 then true
  else if sig.length == 65 then
    [0x01, 0x02, 0x03, 0x81, 0x82, 0x83].contains (sig.getD 64 0)
  else false

def t07 (witness : List (List Nat)) : Nat :=
  -- work from the top of the stack
  let rev := witness.reverse
  let rev := match rev with
    | (0x50 :: _) :: rest@(_ :: _) => rest
    | _ => rev
  match rev with
  | [] => 0
  | [sig] => if t07Sig sig then 1 else 0
  | c :: _script :: _ =>
    let len := c.length
    if len < 33 || (len - 33) % 32 != 0 || (len - 33) / 32 > 128 then 0
    else if (c.headD 0) &&& 0xfe == 0xc0 then 2
    else 3
