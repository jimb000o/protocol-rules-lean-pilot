def t22 (witness : List (List Nat)) : Nat :=
  if witness.length < 2 then 0 else
  -- work from the top of the stack
  let rev := witness.reverse
  let hasAnnex := (rev.headD []).head? == some 0x50
  if witness.length == 2 && hasAnnex then 0 else
  let rev := if hasAnnex then rev.drop 1 else rev
  match rev with
  | c :: _script :: _ =>
    let len := c.length
    if len < 1 || (len - 1) % 32 != 0 || (len - 1) / 32 > 128 then 0
    else
      let c0 := c.headD 0
      if c0 % 2 != 1 then 0
      else if c0 &&& 0xfe == 0xc0 then 1
      else 2
  | _ => 0
