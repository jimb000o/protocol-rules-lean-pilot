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

theorem foldl_value (v : List Nat) : ∀ acc, v.foldl (fun acc b => acc * 256 + b) acc = acc * 256 ^ v.length + value v := by
  induction v with
  | nil => intro acc; simp [value]
  | cons a v ih =>
    intro acc
    simp only [value, List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 256 + a), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

theorem value_cons (a : Nat) (v : List Nat) : value (a :: v) = a * 256 ^ v.length + value v := by
  have := foldl_value v (0 * 256 + a)
  simpa [value] using this

theorem value_lt (v : List Nat) (h : bytes v) : value v < 256 ^ v.length := by
  induction v with
  | nil => simp [value]
  | cons a v ih =>
    have ha : a < 256 := h a (List.mem_cons_self ..)
    have hv := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [value_cons, List.length_cons, Nat.pow_succ]
    have : (a + 1) * 256 ^ v.length ≤ 256 * 256 ^ v.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (256 ^ v.length)]
    omega

theorem value_inj_len : ∀ (v w : List Nat), v.length = w.length → bytes v → bytes w → value v = value w → v = w := by
  intro v
  induction v with
  | nil => intro w hl _ _ _; cases w with
    | nil => rfl
    | cons b w => simp at hl
  | cons a v ih =>
    intro w hl hv hw he
    cases w with
    | nil => simp at hl
    | cons b w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hv' : bytes v := fun c hc => hv c (List.mem_cons_of_mem _ hc)
      have hw' : bytes w := fun c hc => hw c (List.mem_cons_of_mem _ hc)
      have l1 := value_lt v hv'
      have l2 := value_lt w hw'
      rw [value_cons, value_cons, hl] at he
      rw [hl] at l1
      have hP : 0 < 256 ^ w.length := Nat.pow_pos (by omega)
      have hab : a = b := by
        have h1 : (a * 256 ^ w.length + value v) / 256 ^ w.length = a := by
          rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt l1, Nat.add_zero]
        have h2 : (b * 256 ^ w.length + value w) / 256 ^ w.length = b := by
          rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt l2, Nat.add_zero]
        rw [← h1, ← h2, he]
      subst hab
      rw [ih w hl hv' hw' (by omega)]

/-- the value of a valid integer fixes its length -/
theorem value_bounds (v : List Nat) (hk : intOk v) (hb : bytes v) :
    ∃ n, v.length = n + 1 ∧ value v < 128 * 256 ^ n ∧ (n = 0 ∨ ∃ m, n = m + 1 ∧ 128 * 256 ^ m ≤ value v) := by
  match v, hk, hb with
  | [a], hk, _ =>
    have : a < 128 := hk
    refine ⟨0, rfl, ?_, Or.inl rfl⟩
    simp [value]; omega
  | a :: b :: v, hk, hb =>
    have hk' : a < 128 ∧ ¬ (a = 0 ∧ b < 128) := hk
    have hbv : bytes (b :: v) := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have l1 := value_lt (b :: v) hbv
    have e1 := value_cons a (b :: v)
    have e2 := value_cons b v
    refine ⟨v.length + 1, rfl, ?_, Or.inr ⟨v.length, rfl, ?_⟩⟩
    · rw [e1]
      simp only [List.length_cons] at l1 ⊢
      have : (a + 1) * 256 ^ (v.length + 1) ≤ 128 * 256 ^ (v.length + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rw [e1, e2]
      simp only [List.length_cons, Nat.pow_succ]
      by_cases ha : a = 0
      · have : 128 * 256 ^ v.length ≤ b * 256 ^ v.length := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : 1 * (256 ^ v.length * 256) ≤ a * (256 ^ v.length * 256) := Nat.mul_le_mul_right _ (by omega)
        omega

theorem value_inj (v w : List Nat) (hv : intOk v) (hw : intOk w) (bv : bytes v) (bw : bytes w)
    (he : value v = value w) : v = w := by
  apply value_inj_len v w _ bv bw he
  obtain ⟨n, ln, un, cn⟩ := value_bounds v hv bv
  obtain ⟨m, lm, um, cm⟩ := value_bounds w hw bw
  rw [ln, lm]
  rw [he] at un cn
  rcases Nat.lt_trichotomy n m with h | h | h
  · rcases cm with h0 | ⟨k, hk, lk⟩
    · omega
    · have : 256 ^ n ≤ 256 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · rw [h]
  · rcases cn with h0 | ⟨k, hk, lk⟩
    · omega
    · have : 256 ^ m ≤ 256 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

theorem p8 : ∀ (r s r2 s2 : List Nat) (h h2 : Nat), intOk r → intOk s → intOk r2 → intOk s2 → bytes r → bytes s → bytes r2 → bytes s2 →
    ((value r = value r2 ∧ value s = value s2 ∧ h = h2) ↔ encodeSig r s h = encodeSig r2 s2 h2) := by
  intro r s r2 s2 h h2 or1 os1 or2 os2 br bs br2 bs2
  constructor
  · rintro ⟨e1, e2, e3⟩
    rw [value_inj r r2 or1 or2 br br2 e1, value_inj s s2 os1 os2 bs bs2 e2, e3]
  · intro he
    simp only [encodeSig, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and] at he
    obtain ⟨_, hl, he⟩ := he
    obtain ⟨hr, he⟩ := List.append_inj he hl
    simp only [List.cons.injEq, true_and] at he
    obtain ⟨hl2, he⟩ := he
    obtain ⟨hs, he⟩ := List.append_inj he hl2
    simp only [List.cons.injEq, and_true] at he
    exact ⟨by rw [hr], by rw [hs], he⟩
