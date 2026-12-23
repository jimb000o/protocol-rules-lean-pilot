/- BIP 173: a created checksum always verifies -/
def gen : List Nat := [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
/-- one step of the BIP 173 checksum -/
def step (chk v : Nat) : Nat :=
  let b := chk >>> 25
  let c := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
  (List.range 5).foldl (fun acc i => if (b >>> i) &&& 1 = 1 then acc ^^^ gen.getD i 0 else acc) c
def polymod (vs : List Nat) : Nat := vs.foldl step 1
def createChecksum (vs : List Nat) : List Nat :=
  let p := polymod (vs ++ [0, 0, 0, 0, 0, 0]) ^^^ 1
  (List.range 6).map fun i => (p >>> (5 * (5 - i))) &&& 31

-- PROOF

theorem p3 : ∀ vs : List Nat, (∀ v ∈ vs, v < 32) → polymod (vs ++ createChecksum vs) = 1 := by
  sorry
