/-- BIP 341, structural outcome of a taproot spend -/
def t07 (witness : List (List Nat)) : Nat :=
  -- top of the stack first
  let st := witness.reverse
  let st :=
    match st with
    | (0x50 :: _) :: x :: rest => x :: rest   -- annex removed
    | _ => st
  match st with
  | [] => 0
  | [sig] =>
    if sig.length == 64 then 1
    else if sig.length == 65 then
      if [0x01, 0x02, 0x03, 0x81, 0x82, 0x83].contains (sig.getD 64 0) then 1 else 0
    else 0
  | c :: _script :: _ =>
    let len := c.length
    if len < 33 || (len - 33) % 32 != 0 || (len - 33) / 32 > 128 then 0
    else if (c.headD 0) &&& 0xfe == 0xc0 then 2
    else 3
