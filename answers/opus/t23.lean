/-- Ethereum consensus specification, process_justification_and_finalization (checkpoints as epochs) -/
def t23 (currentEpoch oldPrevJustified oldCurJustified oldFinalized : Nat) (bits : List Bool) (totalActive prevTarget curTarget : Nat) : Nat × Nat × Nat × List Bool :=
  if currentEpoch ≤ 1 then (oldPrevJustified, oldCurJustified, oldFinalized, bits)
  else
    let previousEpoch := currentEpoch - 1
    let prevOk := decide (prevTarget * 3 ≥ totalActive * 2)
    let curOk := decide (curTarget * 3 ≥ totalActive * 2)
    -- justification
    let newPrevJustified := oldCurJustified
    let newCurJustified :=
      if curOk then currentEpoch else if prevOk then previousEpoch else oldCurJustified
    let b0 := curOk
    let b1 := prevOk || bits.getD 0 false
    let b2 := bits.getD 1 false
    let b3 := bits.getD 2 false
    -- finalization, later rules override earlier ones
    let f := oldFinalized
    let f := if b1 && b2 && b3 && oldPrevJustified + 3 == currentEpoch then oldPrevJustified else f
    let f := if b1 && b2 && oldPrevJustified + 2 == currentEpoch then oldPrevJustified else f
    let f := if b0 && b1 && b2 && oldCurJustified + 2 == currentEpoch then oldCurJustified else f
    let f := if b0 && b1 && oldCurJustified + 1 == currentEpoch then oldCurJustified else f
    (newPrevJustified, newCurJustified, f, [b0, b1, b2, b3])
