/- BIP 66: a valid signature encoding can be read in only one way -/
def intOk (v : List Nat) : Prop :=
  match v with
  | [] => False
  | [a] => a < 128
  | a :: b :: _ => a < 128 ∧ ¬ (a = 0 ∧ b < 128)
def encodeSig (r s : List Nat) (hashType : Nat) : List Nat :=
  [0x30, 4 + r.length + s.length, 2, r.length] ++ r ++ [2, s.length] ++ s ++ [hashType]
def value (v : List Nat) : Nat := v.foldl (fun acc b => acc * 256 + b) 0
def bytes (v : List Nat) : Prop := ∀ b ∈ v, b < 256

-- PROOF

theorem p8 : ∀ (r s r2 s2 : List Nat) (h h2 : Nat), intOk r → intOk s → intOk r2 → intOk s2 → bytes r → bytes s → bytes r2 → bytes s2 →
    ((value r = value r2 ∧ value s = value s2 ∧ h = h2) ↔ encodeSig r s h = encodeSig r2 s2 h2) := by
  sorry
