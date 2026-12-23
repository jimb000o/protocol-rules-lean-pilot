/-- BIP 431, rules 2 to 5 for a transaction arriving at the mempool -/
def t16 (isTruc : Bool) (vsize : Nat) (ancestors : List (Bool × Nat)) : Bool :=
  if isTruc then
    ancestors.all (fun a => a.1)                 -- rule 2
    && decide (ancestors.length ≤ 1)             -- rule 3, ancestors
    && ancestors.all (fun a => a.2 + 1 ≤ 1)      -- rule 3, descendants of the ancestor
    && decide (vsize ≤ 10000)                    -- rule 4
    && (ancestors.isEmpty || decide (vsize ≤ 1000))  -- rule 5
  else
    ancestors.all (fun a => !a.1)                -- rule 2, second sentence
