/- Ethereum exit queue: no epoch lets out more than its limit -/
def churn (totalActive : Nat) : Nat :=
  let c := max 128000000000 (totalActive / 65536)
  min 256000000000 (c - c % 1000000000)
/-- compute_exit_epoch_and_update_churn: (earliest_exit_epoch, exit_balance_to_consume) -/
def exitStep (cur totalActive : Nat) (st : Nat × Nat) (x : Nat) : Nat × Nat :=
  let e := max st.1 (cur + 5)
  let per := churn totalActive
  let bal := if st.1 < e then per else st.2
  if x > bal then
    let k := (x - bal - 1) / per + 1
    (e + k, bal + k * per - x)
  else (e, bal - x)
def exits (cur totalActive : Nat) (st : Nat × Nat) (xs : List Nat) : Nat × Nat :=
  xs.foldl (exitStep cur totalActive) st

-- PROOF

theorem churn_pos (t : Nat) : 0 < churn t := by
  unfold churn
  simp only
  omega

theorem step_arith (per bal x : Nat) (hp : 0 < per) (hx : bal < x) :
    x ≤ bal + ((x - bal - 1) / per + 1) * per ∧ bal + ((x - bal - 1) / per + 1) * per ≤ x + per := by
  have h1 := Nat.div_add_mod (x - bal - 1) per
  have h2 := Nat.mod_lt (x - bal - 1) hp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  generalize per * ((x - bal - 1) / per) = q at *
  omega

theorem exitStep_inv (cur ta : Nat) (st : Nat × Nat) (S x : Nat)
    (h : st = (0, 0) ∧ S = 0 ∨ (cur + 5 ≤ st.1 ∧ st.2 ≤ churn ta ∧ S + st.2 = (st.1 - (cur + 5) + 1) * churn ta)) :
    cur + 5 ≤ (exitStep cur ta st x).1 ∧ (exitStep cur ta st x).2 ≤ churn ta ∧
      S + x + (exitStep cur ta st x).2 = ((exitStep cur ta st x).1 - (cur + 5) + 1) * churn ta := by
  have hp := churn_pos ta
  -- reduce to a state with a proper epoch and balance
  have core : ∀ e bal, cur + 5 ≤ e → bal ≤ churn ta → S + bal = (e - (cur + 5) + 1) * churn ta →
      let r := if x > bal then
          (e + ((x - bal - 1) / churn ta + 1), bal + ((x - bal - 1) / churn ta + 1) * churn ta - x)
        else (e, bal - x)
      cur + 5 ≤ r.1 ∧ r.2 ≤ churn ta ∧ S + x + r.2 = (r.1 - (cur + 5) + 1) * churn ta := by
    intro e bal he hb hs
    by_cases hx : x > bal
    · simp only [ite_eq_left hx]
      have ha := step_arith (churn ta) bal x hp hx
      generalize (x - bal - 1) / churn ta + 1 = k at *
      have : (e + k - (cur + 5) + 1) = (e - (cur + 5) + 1) + k := by omega
      rw [this, Nat.add_mul, ← hs]
      generalize k * churn ta = q at *
      omega
    · simp only [ite_eq_right hx]
      rw [← hs]
      omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1
    have hm : max 0 (cur + 5) = cur + 5 := by omega
    have := core (cur + 5) (churn ta) (Nat.le_refl _) (Nat.le_refl _) (by rw [h2]; simp)
    simpa [exitStep, hm] using this
  · have hm : max st.1 (cur + 5) = st.1 := by omega
    have := core st.1 st.2 h1 h2 h3
    simpa [exitStep, hm] using this

theorem exits_inv (cur ta : Nat) : ∀ (xs : List Nat) (st : Nat × Nat) (S : Nat),
    (cur + 5 ≤ st.1 ∧ st.2 ≤ churn ta ∧ S + st.2 = (st.1 - (cur + 5) + 1) * churn ta) →
    (exits cur ta st xs).2 ≤ churn ta ∧
      S + xs.sum + (exits cur ta st xs).2 = ((exits cur ta st xs).1 - (cur + 5) + 1) * churn ta := by
  intro xs
  induction xs with
  | nil => intro st S h; simpa [exits] using h.2
  | cons x xs ih =>
    intro st S h
    have := ih (exitStep cur ta st x) (S + x) (exitStep_inv cur ta st S x (Or.inr h))
    simp only [exits, List.foldl_cons, List.sum_cons] at this ⊢
    rw [← Nat.add_assoc S x]
    exact this

theorem p6 : ∀ (cur totalActive : Nat) (xs : List Nat), xs ≠ [] → let r := exits cur totalActive (0, 0) xs
    r.2 ≤ churn totalActive ∧ xs.sum + r.2 = (r.1 - (cur + 5) + 1) * churn totalActive := by
  intro cur ta xs hne
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have := exits_inv cur ta xs (exitStep cur ta (0, 0) x) (0 + x) (exitStep_inv cur ta (0, 0) 0 x (Or.inl ⟨rfl, rfl⟩))
    simp only [exits, List.foldl_cons, List.sum_cons, Nat.zero_add] at this ⊢
    exact this
