def t10Charset : List Nat :=
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList.map Char.toNat

def t10Polymod (values : List Nat) : Nat :=
  let gen := [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
  values.foldl (fun chk v =>
    let b := chk >>> 25
    let chk := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
    (List.range 5).foldl (fun c i =>
      if b.testBit i then c ^^^ gen.getD i 0 else c) chk) 1

def t10Lower (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c

def t10Values : List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    match t10Charset.findIdx? (· == c), t10Values cs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Regroup 5-bit values into bytes; returns the bytes, leftover bit count and leftover value. -/
def t10Regroup (vals : List Nat) : List Nat × Nat × Nat :=
  let (out, bits, acc) := vals.foldl (fun (st : List Nat × Nat × Nat) v =>
    let (out, bits, acc) := st
    let acc := acc * 32 + v
    let bits := bits + 5
    if bits ≥ 8 then
      let bits := bits - 8
      ((acc >>> bits) :: out, bits, acc % 2 ^ bits)
    else (out, bits, acc)) ([], 0, 0)
  (out.reverse, bits, acc)

def t10 (hrp : List Nat) (addr : List Nat) : Option (Nat × List Nat) :=
  let hasLower := addr.any (fun c => 97 ≤ c && c ≤ 122)
  let hasUpper := addr.any (fun c => 65 ≤ c && c ≤ 90)
  if addr.length > 90 || (hasLower && hasUpper) then none else
  let s := addr.map t10Lower
  if !(s.contains 49) then none else
  -- split at the last '1'
  let rev := s.reverse
  let dataPart := (rev.takeWhile (· != 49)).reverse
  let h := (rev.drop (dataPart.length + 1)).reverse
  if h != hrp || h.length < 1 || h.length > 83 || h.any (fun c => c < 33 || c > 126) then none
  else if dataPart.length < 6 then none else
  match t10Values dataPart with
  | none => none
  | some data =>
    match data.take (data.length - 6) with
    | [] => none
    | ver :: rest =>
      let expanded := h.map (· >>> 5) ++ [0] ++ h.map (· &&& 31)
      let const := if ver == 0 then 1 else 0x2bc830a3
      if ver > 16 || t10Polymod (expanded ++ data) != const then none else
      let (prog, bits, acc) := t10Regroup rest
      if bits > 4 || acc != 0 then none
      else if prog.length < 2 || prog.length > 40 then none
      else if ver == 0 && prog.length != 20 && prog.length != 32 then none
      else some (ver, prog)
