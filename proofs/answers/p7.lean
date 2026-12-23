/- BIP 113: the median time past never goes back -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys
def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sort xs)
/-- median time past; block times newest first -/
def mtp (times : List Nat) : Nat :=
  let w := sort (times.take 11)
  w.getD (w.length / 2) 0
/-- every block time is greater than the median time past before it -/
def validChain : List Nat → Prop
  | [] => True
  | t :: rest => (rest = [] ∨ mtp rest < t) ∧ validChain rest

-- PROOF

theorem countP_insertSorted (p : Nat → Bool) (x : Nat) (l : List Nat) :
    (insertSorted x l).countP p = (x :: l).countP p := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · rfl
    · simp only [List.countP_cons] at ih ⊢
      omega

theorem countP_sort (p : Nat → Bool) (l : List Nat) : (sort l).countP p = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sort, countP_insertSorted, List.countP_cons, ih]

theorem mem_insertSorted (x z : Nat) (l : List Nat) : z ∈ insertSorted x l → z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · simp only [List.mem_cons]
      rintro (h | h)
      · exact Or.inr (Or.inl h)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem sorted_insertSorted (x : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    simp only [insertSorted]
    split
    · rename_i hxy
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (h.1 z hz)
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rcases mem_insertSorted x z ys hz with rfl | hz
      · omega
      · exact h.1 z hz

theorem sorted_sort (l : List Nat) : (sort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact sorted_insertSorted x _ ih

theorem length_sort (l : List Nat) : (sort l).length = l.length := by
  have := countP_sort (fun _ => true) l
  simpa using this

/-- at most `i` entries of a sorted list lie below its entry number `i` -/
theorem count_lt_getD (l : List Nat) (h : l.Pairwise (· ≤ ·)) : ∀ i, l.countP (· < l.getD i 0) ≤ i := by
  induction l with
  | nil => intro i; simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    intro i
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.le_zero, List.countP_eq_zero]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · simp
      · have := h.1 z hz
        simpa using this
    | succ i =>
      have := ih h.2 i
      simp only [List.getD_cons_succ, List.countP_cons]
      split <;> omega

theorem le_getD_of_count (m : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    ∀ i, i < l.length → l.countP (· < m) ≤ i → m ≤ l.getD i 0 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    intro i hi hc
    cases i with
    | zero =>
      simp only [Nat.le_zero, List.countP_eq_zero] at hc
      have := hc y (List.mem_cons_self ..)
      simpa using this
    | succ i =>
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hi
      simp only [List.countP_cons] at hc
      by_cases hy : y < m
      · apply ih h.2 i (by omega)
        simp only [hy, decide_true, ite_true] at hc
        omega
      · have hi' : i < ys.length := by omega
        have : ys.getD i 0 ∈ ys := by
          simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
        have := h.1 _ this
        omega

theorem p7 : ∀ (t : Nat) (times : List Nat), 11 ≤ times.length → validChain (t :: times) → mtp times ≤ mtp (t :: times) := by
  intro t times hlen hv
  have ht : mtp times < t := by
    rcases hv.1 with h | h
    · subst h; simp at hlen
    · exact h
  have hl1 : (times.take 11).length = 11 := by rw [List.length_take]; omega
  have hl2 : ((t :: times).take 11).length = 11 := by rw [List.length_take, List.length_cons]; omega
  have e1 : mtp times = (sort (times.take 11)).getD 5 0 := by
    simp only [mtp, length_sort, hl1]
  have e2 : mtp (t :: times) = (sort ((t :: times).take 11)).getD 5 0 := by
    simp only [mtp, length_sort, hl2]
  have c1 := count_lt_getD _ (sorted_sort (times.take 11)) 5
  rw [← e1, countP_sort] at c1
  rw [e2]
  apply le_getD_of_count _ _ (sorted_sort _) 5 (by rw [length_sort, hl2]; omega)
  rw [countP_sort]
  have h10 : (times.take 10).countP (· < mtp times) ≤ (times.take 11).countP (· < mtp times) := by
    apply List.Sublist.countP_le
    have : times.take 10 = (times.take 11).take 10 := by rw [List.take_take]; rfl
    rw [this]
    exact List.take_sublist _ _
  have : (t :: times).take 11 = t :: times.take 10 := rfl
  rw [this, List.countP_cons]
  have hnt : ¬ t < mtp times := by omega
  simp only [hnt, decide_false]
  simp
  omega
