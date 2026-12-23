/- BIP 173: every single wrong character is detected -/
def gen : List Nat := [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
/-- one step of the BIP 173 checksum -/
def step (chk v : Nat) : Nat :=
  let b := chk >>> 25
  let c := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
  (List.range 5).foldl (fun acc i => if (b >>> i) &&& 1 = 1 then acc ^^^ gen.getD i 0 else acc) c
def polymod (vs : List Nat) : Nat := vs.foldl step 1

-- PROOF

theorem p4 : ∀ (pre post : List Nat) (a b : Nat), (∀ v ∈ pre, v < 32) → (∀ v ∈ post, v < 32) → a < 32 → b < 32 → a ≠ b → polymod (pre ++ a :: post) = 1 → polymod (pre ++ b :: post) ≠ 1 := by
  sorry
