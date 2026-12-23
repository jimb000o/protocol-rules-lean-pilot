-- BIP 173 / BIP 350: decoding a segwit address
def cs10 : List Nat := "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList.map Char.toNat

def findIdx10 : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | y :: ys, x, i => if y == x then some i else findIdx10 ys x (i + 1)

def lastIdx10 (x : Nat) : List Nat → Nat → Option Nat → Option Nat
  | [], _, acc => acc
  | y :: ys, i, acc => lastIdx10 x ys (i + 1) (if y == x then some i else acc)

def lowerC10 (c : Nat) : Nat := if decide (65 ≤ c) && decide (c ≤ 90) then c + 32 else c
def isUpperC10 (c : Nat) : Bool := decide (65 ≤ c) && decide (c ≤ 90)
def isLowerC10 (c : Nat) : Bool := decide (97 ≤ c) && decide (c ≤ 122)

def applyGens10 (b : Nat) : List Nat → Nat → Nat → Nat
  | [], _, c => c
  | g :: gs, i, c => applyGens10 b gs (i + 1) (if ((b >>> i) &&& 1) == 1 then c ^^^ g else c)

def polymod10Step (chk v : Nat) : Nat :=
  let b := chk >>> 25
  applyGens10 b [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3] 0
    (((chk &&& 0x1ffffff) <<< 5) ^^^ v)

def polymod10 (vals : List Nat) : Nat := vals.foldl polymod10Step 1

def hrpExpand10 (h : List Nat) : List Nat :=
  h.map (fun c => c >>> 5) ++ [0] ++ h.map (fun c => c &&& 31)

-- 5-bit to 8-bit regrouping without padding; leftover must be at most 4 zero bits
def convert10 : List Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], acc, bits, out => if decide (bits ≤ 4) && acc == 0 then some out.reverse else none
  | v :: vs, acc, bits, out =>
    let acc' := (acc <<< 5) ||| v
    let bits' := bits + 5
    if decide (8 ≤ bits') then
      let b2 := bits' - 8
      convert10 vs (acc' &&& ((1 <<< b2) - 1)) b2 (((acc' >>> b2) &&& 0xff) :: out)
    else convert10 vs acc' bits' out

def t10 (hrp : List Nat) (addr : List Nat) : Option (Nat × List Nat) :=
  let n := addr.length
  let inCharset := addr.all (fun c => decide (33 ≤ c) && decide (c ≤ 126))
  let hasUp := addr.any isUpperC10
  let hasLow := addr.any isLowerC10
  if !(decide (n ≤ 90) && inCharset && !(hasUp && hasLow)) then none
  else
    let low := addr.map lowerC10
    match lastIdx10 49 low 0 none with
    | none => none
    | some p =>
      let hrpPart := low.take p
      let dataPart := low.drop (p + 1)
      if !(hrpPart == hrp && decide (1 ≤ p) && decide (p ≤ 83) && decide (6 ≤ dataPart.length)) then none
      else
        match dataPart.mapM (fun c => findIdx10 cs10 c 0) with
        | none => none
        | some vals =>
          let v0 := vals.headD 0
          if decide (16 < v0) then none
          else
            let chkConst := if v0 == 0 then 1 else 0x2bc830a3
            if polymod10 (hrpExpand10 hrp ++ vals) != chkConst then none
            else
              let payload := (vals.drop 1).take (vals.length - 7)
              match convert10 payload 0 0 [] with
              | none => none
              | some prog =>
                let len := prog.length
                if !(decide (2 ≤ len) && decide (len ≤ 40)) then none
                else if v0 == 0 && !(len == 20 || len == 32) then none
                else some (v0, prog)
