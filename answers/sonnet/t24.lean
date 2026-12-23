def t24 (currentEpoch earliestExitEpoch exitBalanceToConsume totalActive exitBalance : Nat) : Nat × Nat :=
  let churn := max 128000000000 (totalActive / 65536)
  let churn := churn - churn % 1000000000
  let perEpoch := min 256000000000 churn
  let earliest := max earliestExitEpoch (currentEpoch + 1 + 4)
  let toConsume := if earliestExitEpoch < earliest then perEpoch else exitBalanceToConsume
  let (earliest, toConsume) :=
    if exitBalance > toConsume then
      let additional := (exitBalance - toConsume - 1) / perEpoch + 1
      (earliest + additional, toConsume + additional * perEpoch)
    else (earliest, toConsume)
  (earliest, toConsume - exitBalance)
