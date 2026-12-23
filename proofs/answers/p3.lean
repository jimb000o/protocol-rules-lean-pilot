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

theorem step_small (x v : Nat) (hx : x < 2 ^ 25) (hv : v < 32) : step x v = 32 * x + v := by
  have hp : ∀ k g, 25 ≤ k → pick x k g = 0 := by
    intro k g hk
    unfold pick
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))]
    simp
  rw [step_eq, hp 25 _ (by omega), hp 26 _ (by omega), hp 27 _ (by omega), hp 28 _ (by omega),
    hp 29 _ (by omega)]
  simp only [Nat.xor_zero]
  have hm : x &&& 0x1ffffff = x := by
    have := Nat.and_two_pow_sub_one_eq_mod x 25
    rw [Nat.mod_eq_of_lt hx] at this
    exact this
  rw [hm]
  have : x <<< 5 ^^^ v = x <<< 5 ||| v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : 5 ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show v < 2 ^ 5 from hv)
        (Nat.pow_le_pow_right (by omega) hi))]
      simp
    · simp [hi]
  rw [this, ← Nat.shiftLeft_add_eq_or_of_lt (show v < 2 ^ 5 from hv), Nat.shiftLeft_eq]
  omega

theorem digit (p k : Nat) : (p >>> k) &&& 31 = p / 2 ^ k % 32 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

/-- feeding the six 5-bit digits of `p` into the zero state gives back `p` -/
theorem pack (p : Nat) (h : p < 2 ^ 30) :
    ((List.range 6).map fun i => (p >>> (5 * (5 - i))) &&& 31).foldl step 0 = p := by
  have r : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  simp only [r, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, digit]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  have go : ∀ x v y : Nat, x < 2 ^ 25 → v < 32 → 32 * x + v = y → step x v = y :=
    fun x v y hx hv e => (step_small x v hx hv).trans e
  rw [go 0 (p / 33554432 % 32) (p / 33554432) (by omega) (by omega) (by omega)]
  rw [go (p / 33554432) (p / 1048576 % 32) (p / 1048576) (by omega) (by omega) (by omega)]
  rw [go (p / 1048576) (p / 32768 % 32) (p / 32768) (by omega) (by omega) (by omega)]
  rw [go (p / 32768) (p / 1024 % 32) (p / 1024) (by omega) (by omega) (by omega)]
  rw [go (p / 1024) (p / 32 % 32) (p / 32) (by omega) (by omega) (by omega)]
  rw [go (p / 32) (p % 32) p (by omega) (by omega) (by omega)]

/-- six more symbols split into the part with zero symbols and the part from state zero -/
theorem fold6 (s a b c d e f : Nat) : [a, b, c, d, e, f].foldl step s
    = [0, 0, 0, 0, 0, 0].foldl step s ^^^ [a, b, c, d, e, f].foldl step 0 := by
  have go : ∀ x y v : Nat, step (x ^^^ y) v = step x 0 ^^^ step y v := by
    intro x y v
    have := step_xor x y 0 v
    rwa [Nat.zero_xor] at this
  have h := go s 0 a
  rw [Nat.xor_zero] at h
  simp only [List.foldl_cons, List.foldl_nil]
  rw [h, go, go, go, go, go]

theorem p3 : ∀ vs : List Nat, (∀ v ∈ vs, v < 32) → polymod (vs ++ createChecksum vs) = 1 := by
  intro vs _
  have hq : polymod (vs ++ [0, 0, 0, 0, 0, 0]) < 2 ^ 30 := by
    unfold polymod
    rw [show vs ++ [0, 0, 0, 0, 0, 0] = (vs ++ [0, 0, 0, 0, 0]) ++ [0] by simp, List.foldl_append]
    rw [List.foldl_cons, List.foldl_nil]
    exact step_lt _ 0 (by decide)
  have hp : polymod (vs ++ [0, 0, 0, 0, 0, 0]) ^^^ 1 < 2 ^ 30 := Nat.xor_lt_two_pow hq (by decide)
  have hk := pack _ hp
  have hl : ∃ a b c d e f, createChecksum vs = [a, b, c, d, e, f] := ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨a, b, c, d, e, f, hl⟩ := hl
  have hc := hl
  unfold createChecksum at hc
  simp only at hc
  rw [hc] at hk
  have h6 := fold6 (vs.foldl step 1) a b c d e f
  rw [hk] at h6
  rw [hl]
  unfold polymod at h6 ⊢
  rw [List.foldl_append, h6, List.foldl_append, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
