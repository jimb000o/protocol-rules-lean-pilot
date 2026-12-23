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

theorem p6 : ∀ (cur totalActive : Nat) (xs : List Nat), xs ≠ [] → let r := exits cur totalActive (0, 0) xs
    r.2 ≤ churn totalActive ∧ xs.sum + r.2 = (r.1 - (cur + 5) + 1) * churn totalActive := by
  sorry
