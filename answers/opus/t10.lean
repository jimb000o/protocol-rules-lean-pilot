/-- "qpzry9x8gf2tvdw0s3jn54khce6mua7l" -/
def t10Charset : List Nat :=
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList.map Char.toNat

def t10Polymod (values : List Nat) : Nat :=
  let gen := [(0, 0x3b6a57b2), (1, 0x26508e6d), (2, 0x1ea119fa), (3, 0x3d4233dd), (4, 0x2a1462b3)]
  values.foldl (fun chk v =>
    let b := chk >>> 25
    let chk := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
    gen.foldl (fun c (p : Nat × Nat) => if b.testBit p.1 then c ^^^ p.2 else c) chk) 1

def t10HrpExpand (s : List Nat) : List Nat :=
  s.map (· >>> 5) ++ [0] ++ s.map (· &&& 31)

def t10IsUpper (c : Nat) : Bool := 65 ≤ c && c ≤ 90
def t10IsLower (c : Nat) : Bool := 97 ≤ c && c ≤ 122

/-- Regroup 5-bit values to bytes. `acc` holds the `nb` (< 8) pending bits.
    The incomplete group at the end must be at most 4 bits, all zero. -/
def t10ToBytes : List Nat → Nat → Nat → Option (List Nat)
  | [], acc, nb => if nb ≤ 4 && acc == 0 then some [] else none
  | v :: vs, acc, nb =>
    let acc := acc * 32 + v
    let nb := nb + 5
    if nb ≥ 8 then
      let r := nb - 8
      (t10ToBytes vs (acc % 2 ^ r) r).map (fun bs => acc / 2 ^ r :: bs)
    else t10ToBytes vs acc nb

/-- BIP 173 / BIP 350, segwit address decoding -/
def t10 (hrp : List Nat) (addr : List Nat) : Option (Nat × List Nat) :=
  if addr.length > 90 then none
  else if addr.any (fun c => c < 33 || c > 126) then none
  else if addr.any t10IsUpper && addr.any t10IsLower then none
  else
    let s := addr.map (fun c => if t10IsUpper c then c + 32 else c)
    -- split at the last '1'
    let revData := s.reverse.takeWhile (· != 49)
    let data := revData.reverse
    if data.length == s.length then none   -- no separator
    else
      let h := s.take (s.length - data.length - 1)
      if h.length < 1 || h.length > 83 || h != hrp then none
      else if data.length < 6 then none
      else
        match data.mapM (fun c => t10Charset.idxOf? c) with
        | none => none
        | some vals =>
          match vals.take (vals.length - 6) with
          | [] => none
          | ver :: prog5 =>
            if ver > 16 then none
            else if t10Polymod (t10HrpExpand h ++ vals)
                != (if ver == 0 then 1 else 0x2bc830a3) then none
            else
              match t10ToBytes prog5 0 0 with
              | none => none
              | some prog =>
                let n := prog.length
                if n < 2 || n > 40 then none
                else if ver == 0 && n != 20 && n != 32 then none
                else some (ver, prog)
