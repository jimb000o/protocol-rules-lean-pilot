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

theorem p7 : ∀ (t : Nat) (times : List Nat), 11 ≤ times.length → validChain (t :: times) → mtp times ≤ mtp (t :: times) := by
  sorry
