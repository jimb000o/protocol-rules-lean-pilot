/- BIP 342: decoding a script in two parts -/
def isSuccess (o : Nat) : Bool :=
  o == 80 || o == 98 || (126 ≤ o && o ≤ 129) || (131 ≤ o && o ≤ 134) || o == 137 || o == 138
    || o == 141 || o == 142 || (149 ≤ o && o ≤ 153) || (187 ≤ o && o ≤ 254)
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs
/-- 0 = fails, 1 = succeeds because of an OP_SUCCESSx, 2 = goes on to the next step -/
def decodeAux : Nat → List Nat → Nat
  | _, [] => 2
  | 0, _ :: _ => 0
  | fuel + 1, o :: rest =>
    if isSuccess o then 1
    else if 1 ≤ o ∧ o ≤ 75 then
      if rest.length < o then 0 else decodeAux fuel (rest.drop o)
    else if 76 ≤ o ∧ o ≤ 78 then
      let w := if o = 76 then 1 else if o = 77 then 2 else 4
      let n := le (rest.take w)
      if rest.length < w ∨ rest.length - w < n then 0 else decodeAux fuel (rest.drop (w + n))
    else decodeAux fuel rest
def decode (s : List Nat) : Nat := decodeAux s.length s

-- PROOF

theorem decodeAux_fuel : ∀ (f g : Nat) (s : List Nat), s.length ≤ f → s.length ≤ g → decodeAux f s = decodeAux g s := by
  intro f
  induction f with
  | zero =>
    intro g s hf _
    cases s with
    | nil => cases g <;> rfl
    | cons o rest => simp at hf
  | succ f ih =>
    intro g s hf hg
    cases s with
    | nil => cases g <;> rfl
    | cons o rest =>
      cases g with
      | zero => simp at hg
      | succ g =>
        simp only [List.length_cons] at hf hg
        have key : ∀ k, decodeAux f (rest.drop k) = decodeAux g (rest.drop k) := by
          intro k
          apply ih <;> simp only [List.length_drop] <;> omega
        have key0 : decodeAux f rest = decodeAux g rest := ih g rest (by omega) (by omega)
        simp only [decodeAux, key, key0]

theorem decode_append : ∀ (f g k : Nat) (a b : List Nat), a.length ≤ f → (a ++ b).length ≤ g → b.length ≤ k →
    (decodeAux f a = 2 → decodeAux g (a ++ b) = decodeAux k b) ∧ (decodeAux f a = 1 → decodeAux g (a ++ b) = 1) := by
  intro f
  induction f with
  | zero =>
    intro g k a b hf hg hk
    cases a with
    | nil =>
      refine ⟨fun _ => decodeAux_fuel g k b hg hk, fun h => ?_⟩
      simp [decodeAux] at h
    | cons o rest => simp at hf
  | succ f ih =>
    intro g k a b hf hg hk
    cases a with
    | nil =>
      refine ⟨fun _ => decodeAux_fuel g k b hg hk, fun h => ?_⟩
      simp [decodeAux] at h
    | cons o rest =>
      cases g with
      | zero => simp at hg
      | succ g =>
        simp only [List.length_cons, List.cons_append, List.length_append] at hf hg
        have key : ∀ n, n ≤ rest.length →
            (decodeAux f (rest.drop n) = 2 → decodeAux g ((rest ++ b).drop n) = decodeAux k b) ∧
            (decodeAux f (rest.drop n) = 1 → decodeAux g ((rest ++ b).drop n) = 1) := by
          intro n hn
          rw [List.drop_append_of_le_length hn]
          apply ih _ _ _ _ _ _ hk
          · simp only [List.length_drop]; omega
          · simp only [List.length_append, List.length_drop]; omega
        have key0 := key 0 (Nat.zero_le _)
        simp only [List.drop_zero] at key0
        simp only [List.cons_append, decodeAux]
        by_cases h1 : isSuccess o = true
        · simp [h1]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : 1 ≤ o ∧ o ≤ 75
          · rw [ite_eq_left h2, ite_eq_left h2]
            by_cases h3 : rest.length < o
            · simp [h3]
            · have h4 : ¬ (rest ++ b).length < o := by rw [List.length_append]; omega
              rw [ite_eq_right h3, ite_eq_right h4]
              exact key o (by omega)
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : 76 ≤ o ∧ o ≤ 78
            · rw [ite_eq_left h3, ite_eq_left h3]
              generalize (if o = 76 then 1 else if o = 77 then 2 else 4) = w
              by_cases h5 : rest.length < w ∨ rest.length - w < le (rest.take w)
              · simp [h5]
              · have h6 : (rest ++ b).take w = rest.take w := List.take_append_of_le_length (by omega)
                have h7 : ¬ ((rest ++ b).length < w ∨ (rest ++ b).length - w < le (rest.take w)) := by
                  rw [List.length_append]; omega
                simp only [h6]
                rw [ite_eq_right h5, ite_eq_right h7]
                exact key _ (by omega)
            · rw [ite_eq_right h3, ite_eq_right h3]
              exact key0

theorem p5 : ∀ a b : List Nat, (decode a = 2 → decode (a ++ b) = decode b) ∧ (decode a = 1 → decode (a ++ b) = 1) := by
  intro a b
  exact decode_append _ _ _ a b (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
