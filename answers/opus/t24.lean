def t24Churn (totalActive : Nat) : Nat :=
  let churn := max 128000000000 (totalActive / 65536)
  min 256000000000 (churn - churn % 1000000000)

/-- Ethereum Electra, compute_exit_epoch_and_update_churn -/
def t24 (currentEpoch earliestExitEpoch exitBalanceToConsume totalActive exitBalance : Nat) : Nat × Nat :=
  let earliest := max earliestExitEpoch (currentEpoch + 1 + 4)
  let perEpochChurn := t24Churn totalActive
  let toConsume := if earliestExitEpoch < earliest then perEpochChurn else exitBalanceToConsume
  if exitBalance > toConsume then
    let balanceToProcess := exitBalance - toConsume
    let additional := (balanceToProcess - 1) / perEpochChurn + 1
    (earliest + additional, toConsume + additional * perEpochChurn - exitBalance)
  else
    (earliest, toConsume - exitBalance)
