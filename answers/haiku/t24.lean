-- Electra: compute_exit_epoch_and_update_churn, returns (earliest_exit_epoch, exit_balance_to_consume)
def t24 (currentEpoch earliestExitEpoch exitBalanceToConsume totalActive exitBalance : Nat) : Nat × Nat :=
  let balanceChurn0 := max 128000000000 (totalActive / 65536)
  let balanceChurn := balanceChurn0 - balanceChurn0 % 1000000000
  let perEpoch := min 256000000000 balanceChurn
  let activationExit := currentEpoch + 1 + 4
  let earliest0 := max earliestExitEpoch activationExit
  let toConsume0 := if earliestExitEpoch < earliest0 then perEpoch else exitBalanceToConsume
  let (earliest1, toConsume1) :=
    if exitBalance > toConsume0 then
      let bal := exitBalance - toConsume0
      let additional := (bal - 1) / perEpoch + 1
      (earliest0 + additional, toConsume0 + additional * perEpoch)
    else (earliest0, toConsume0)
  (earliest1, toConsume1 - exitBalance)
