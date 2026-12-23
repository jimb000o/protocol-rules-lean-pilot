/-- BIP 360, structural outcome of a P2MR spend -/
def t22 (witness : List (List Nat)) : Nat :=
  -- top of the stack first
  let st := witness.reverse
  let st :=
    match st with
    | (0x50 :: _) :: x :: y :: rest => x :: y :: rest   -- annex removed
    | [0x50 :: _, _] => []                              -- exactly two elements, last starts with 0x50: fail
    | _ => st
  match st with
  | c :: _script :: _ =>
    let len := c.length
    let c0 := c.headD 0
    if len < 1 || (len - 1) % 32 != 0 || (len - 1) / 32 > 128 then 0
    else if c0 &&& 1 != 1 then 0
    else if c0 &&& 0xfe == 0xc0 then 1
    else 2
  | _ => 0
