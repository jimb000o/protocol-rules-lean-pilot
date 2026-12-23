/- BIP 173: every single wrong character is detected -/
def gen : List Nat := [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
/-- one step of the BIP 173 checksum -/
def step (chk v : Nat) : Nat :=
  let b := chk >>> 25
  let c := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
  (List.range 5).foldl (fun acc i => if (b >>> i) &&& 1 = 1 then acc ^^^ gen.getD i 0 else acc) c
def polymod (vs : List Nat) : Nat := vs.foldl step 1

-- PROOF

/-- contribution of one generator word -/
def pick (chk k g : Nat) : Nat := if chk.testBit k then g else 0

theorem cond_eq (chk i : Nat) : ((chk >>> 25 >>> i) &&& 1 = 1) ↔ chk.testBit (25 + i) = true := by
  rw [← Nat.shiftRight_add, Nat.testBit, Nat.and_comm]
  have : 1 &&& chk >>> (25 + i) = (chk >>> (25 + i)) % 2 := by
    rw [Nat.and_comm, Nat.and_one_is_mod]
  rw [this]
  have := Nat.mod_two_eq_zero_or_one (chk >>> (25 + i))
  rcases this with h | h <;> simp [h]

theorem ite_xor (c : Prop) [Decidable c] (a g : Nat) :
    (if c then a ^^^ g else a) = a ^^^ (if c then g else 0) := by
  split <;> simp

theorem step_eq (chk v : Nat) : step chk v =
    ((chk &&& 0x1ffffff) <<< 5) ^^^ v ^^^ pick chk 25 0x3b6a57b2 ^^^ pick chk 26 0x26508e6d
      ^^^ pick chk 27 0x1ea119fa ^^^ pick chk 28 0x3d4233dd ^^^ pick chk 29 0x2a1462b3 := by
  have r : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [step, r, List.foldl_cons, List.foldl_nil, cond_eq, ite_xor, pick, gen]
  rfl

theorem pick_xor (a b k g : Nat) : pick (a ^^^ b) k g = pick a k g ^^^ pick b k g := by
  unfold pick
  rw [Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> simp

theorem step_xor (a b v w : Nat) : step (a ^^^ b) (v ^^^ w) = step a v ^^^ step b w := by
  simp only [step_eq, pick_xor, Nat.and_xor_distrib_right, Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem pick_lt (a k g : Nat) (h : g < 2 ^ 30) : pick a k g < 2 ^ 30 := by
  unfold pick; split <;> omega

theorem step_lt (a v : Nat) (h : v < 2 ^ 30) : step a v < 2 ^ 30 := by
  rw [step_eq]
  have h0 : (a &&& 0x1ffffff) <<< 5 < 2 ^ 30 := by
    have : a &&& 0x1ffffff ≤ 0x1ffffff := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  repeat (first
    | exact h0
    | exact h
    | exact pick_lt _ _ _ (by decide)
    | apply Nat.xor_lt_two_pow)

/-- the generator words are independent already in their low five bits -/
theorem low_bits : ∀ b0 b1 b2 b3 b4 : Bool,
    ((if b0 then 0x3b6a57b2 else 0) ^^^ (if b1 then 0x26508e6d else 0)
      ^^^ (if b2 then 0x1ea119fa else 0) ^^^ (if b3 then 0x3d4233dd else 0)
      ^^^ (if b4 then 0x2a1462b3 else 0)) % 32 = 0 →
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false := by
  decide

/-- one step never sends a nonzero 30-bit difference to zero -/
theorem step_ne_zero (d : Nat) (hd : d < 2 ^ 30) (h : step d 0 = 0) : d = 0 := by
  rw [step_eq, Nat.xor_zero] at h
  have h32 := congrArg (· % 2 ^ 5) h
  simp only [Nat.xor_mod_two_pow, Nat.zero_mod] at h32
  have hs : (d &&& 0x1ffffff) <<< 5 % 2 ^ 5 = 0 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_mod_left _ _
  rw [hs, Nat.zero_xor] at h32
  simp only [← Nat.xor_mod_two_pow] at h32
  obtain ⟨h0, h1, h2, h3, h4⟩ := low_bits (d.testBit 25) (d.testBit 26) (d.testBit 27)
    (d.testBit 28) (d.testBit 29) h32
  simp only [pick, h0, h1, h2, h3, h4] at h
  simp only [Bool.false_eq_true, ite_false, Nat.xor_zero, Nat.shiftLeft_eq] at h
  have hm : d &&& 0x1ffffff = d % 2 ^ 25 := Nat.and_two_pow_sub_one_eq_mod d 25
  rw [hm] at h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 25
  · have := Nat.testBit_mod_two_pow d 25 i
    rw [show d % 2 ^ 25 = 0 by omega] at this
    simpa [hi] using this.symm
  · by_cases h30 : 30 ≤ i
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) h30))
    · have : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
      rcases this with e | e | e | e | e <;> subst e <;> assumption

/-- a nonzero difference stays nonzero whatever equal symbols follow -/
theorem fold_inj (post : List Nat) : ∀ s d : Nat, d < 2 ^ 30 →
    post.foldl step (s ^^^ d) = post.foldl step s → d = 0 := by
  induction post with
  | nil =>
    intro s d _ h
    have h2 := congrArg (s ^^^ ·) h
    simpa [← Nat.xor_assoc] using h2
  | cons v post ih =>
    intro s d hd h
    have e : step (s ^^^ d) v = step s v ^^^ step d 0 := by
      have := step_xor s d v 0
      rwa [Nat.xor_zero] at this
    rw [List.foldl_cons, List.foldl_cons, e] at h
    exact step_ne_zero d hd (ih _ _ (step_lt d 0 (by decide)) h)

theorem step_zero (v : Nat) : step 0 v = v := by
  rw [step_eq]; simp [pick]

theorem p4 : ∀ (pre post : List Nat) (a b : Nat), (∀ v ∈ pre, v < 32) → (∀ v ∈ post, v < 32) → a < 32 → b < 32 → a ≠ b → polymod (pre ++ a :: post) = 1 → polymod (pre ++ b :: post) ≠ 1 := by
  intro pre post a b _ _ ha hb hab h1 h2
  unfold polymod at h1 h2
  rw [List.foldl_append, List.foldl_cons] at h1 h2
  have hx : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have e : step (pre.foldl step 1) b = step (pre.foldl step 1) a ^^^ (a ^^^ b) := by
    have := step_xor (pre.foldl step 1) 0 a (a ^^^ b)
    rwa [hx, Nat.xor_zero, step_zero] at this
  rw [e] at h2
  have hd : a ^^^ b < 2 ^ 30 := Nat.xor_lt_two_pow (by omega) (by omega)
  have h0 := fold_inj post _ _ hd (h2.trans h1.symm)
  apply hab
  rw [h0, Nat.xor_zero] at hx
  exact hx
