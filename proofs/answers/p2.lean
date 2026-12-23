/- ZIP 208: the supply cap of 21 million ZEC -/
def halving (h : Nat) : Nat :=
  if h < 653600 then (h - 10000) / 840000 else (2 * (653600 - 10000) + (h - 653600)) / 1680000
def subsidy (h : Nat) : Nat :=
  if h < 10000 then 62500 * h
  else if h < 20000 then 62500 * (h + 1)
  else if h < 653600 then 1250000000 / 2 ^ halving h
  else 1250000000 / (2 * 2 ^ halving h)
/-- everything paid out in the blocks below height `n` -/
def supply : Nat → Nat
  | 0 => 0
  | n + 1 => supply n + subsidy n

-- PROOF

set_option linter.unusedSectionVars false
section
-- everything is proved for any `S` with the two equations of `supply`, so that `supply` is never unfolded
variable {S : Nat → Nat} (h0 : S 0 = 0) (hS : ∀ n, S (n + 1) = S n + subsidy n)
include h0 hS

theorem phase1 (n : Nat) (h : n ≤ 10000) : 2 * S n + 62500 * n = 62500 * (n * n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have := ih (by omega)
    have hs : subsidy n = 62500 * n := by unfold subsidy; rw [ite_eq_left (by omega)]
    have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    rw [hS, hs, e]
    omega

theorem phase2 (k : Nat) (h : k ≤ 10000) :
    2 * S (10000 + k) = 2 * S 10000 + 62500 * (k * k) + 62500 * 20001 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega)
    have hs : subsidy (10000 + k) = 62500 * (10000 + k + 1) := by
      unfold subsidy; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    rw [← Nat.add_assoc, hS, hs, e]
    omega

theorem at_20000 : S 20000 = 12500000000000 := by
  have h1 := phase1 h0 hS 10000 (by omega)
  have h1' : S 10000 = 3124687500000 := by omega
  have h2 := phase2 h0 hS 10000 (by omega)
  rw [h1', show 10000 + 10000 = 20000 from rfl] at h2
  omega

theorem phase3 (k : Nat) (h : k ≤ 633600) :
    S (20000 + k) = 12500000000000 + 1250000000 * k := by
  induction k with
  | zero => simpa using (at_20000 h0 hS)
  | succ k ih =>
    have := ih (by omega)
    have hh : halving (20000 + k) = 0 := by
      unfold halving; rw [ite_eq_left (by omega)]; omega
    have hs : subsidy (20000 + k) = 1250000000 := by
      unfold subsidy
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hh]
    rw [← Nat.add_assoc, hS, hs]
    omega

theorem phase4 (k : Nat) (h : k ≤ 392800) :
    S (653600 + k) = 804500000000000 + 625000000 * k := by
  induction k with
  | zero =>
    have := phase3 h0 hS 633600 (by omega)
    simpa using this
  | succ k ih =>
    have := ih (by omega)
    have hh : halving (653600 + k) = 0 := by
      unfold halving; rw [ite_eq_right (by omega)]; omega
    have hs : subsidy (653600 + k) = 625000000 := by
      unfold subsidy
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hh]
    rw [← Nat.add_assoc, hS, hs]
    omega

theorem at_1046400 : S 1046400 = 1050000000000000 := by
  have := phase4 h0 hS 392800 (by omega)
  simpa using this

/-- within one halving period starting at `s`, supply grows by at most `c` per block -/
theorem period (k r : Nat) (h : r ≤ 1680000) :
    S (1046400 + 1680000 * k + r)
      ≤ S (1046400 + 1680000 * k) + r * (1250000000 / (4 * 2 ^ k)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := ih (by omega)
    have hh : halving (1046400 + 1680000 * k + r) = k + 1 := by
      unfold halving; rw [ite_eq_right (by omega)]; omega
    have hs : subsidy (1046400 + 1680000 * k + r) = 1250000000 / (4 * 2 ^ k) := by
      unfold subsidy
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hh]
      congr 1
      rw [Nat.pow_succ]; omega
    rw [← Nat.add_assoc, hS, hs, Nat.succ_mul r]
    omega

/-- what is left for later periods, scaled by the denominator -/
theorem starts (k : Nat) :
    S (1046400 + 1680000 * k) * 2 ^ k + 1050000000000000 ≤ 2100000000000000 * 2 ^ k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, (at_1046400 h0 hS), Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    decide
  | succ k ih =>
    have hp := period h0 hS k 1680000 (Nat.le_refl _)
    have e : 1046400 + 1680000 * (k + 1) = 1046400 + 1680000 * k + 1680000 := by omega
    rw [e, Nat.pow_succ]
    generalize S (1046400 + 1680000 * k + 1680000) = A' at *
    generalize S (1046400 + 1680000 * k) = A at *
    have hd : 4 * 2 ^ k * (1250000000 / (4 * 2 ^ k)) ≤ 1250000000 := Nat.mul_div_le _ _
    generalize 1250000000 / (4 * 2 ^ k) = q at *
    generalize 2 ^ k = D at *
    have hm := Nat.mul_le_mul_right D hp
    rw [Nat.add_mul] at hm
    have e1 : 1680000 * q * D = 1680000 * (D * q) := by
      rw [Nat.mul_assoc, Nat.mul_comm q D]
    have e2 : 4 * D * q = 4 * (D * q) := Nat.mul_assoc _ _ _
    have e3 : A' * (D * 2) = 2 * (A' * D) := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [e1] at hm
    rw [e2] at hd
    rw [e3]
    omega

theorem mono (a k : Nat) : S a ≤ S (a + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [← Nat.add_assoc, hS]; omega

end

theorem p2 : ∀ n : Nat, supply n ≤ 21000000 * 100000000 := by
  intro n
  have hk := starts (S := supply) rfl (fun _ => rfl) n
  have hm : supply n ≤ supply (1046400 + 1680000 * n) := by
    have := mono (S := supply) rfl (fun _ => rfl) n (1046400 + 1680000 * n - n)
    rwa [show n + (1046400 + 1680000 * n - n) = 1046400 + 1680000 * n by omega] at this
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have : supply (1046400 + 1680000 * n) ≤ 2100000000000000 :=
    Nat.le_of_mul_le_mul_right (by omega : _ * 2 ^ n ≤ _ * 2 ^ n) hpos
  omega
