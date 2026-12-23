def t23 (currentEpoch oldPrevJustified oldCurJustified oldFinalized : Nat) (bits : List Bool) (totalActive prevTarget curTarget : Nat) : Nat × Nat × Nat × List Bool :=
  if currentEpoch ≤ 0 + 1 then (oldPrevJustified, oldCurJustified, oldFinalized, bits)
  else
    let previousEpoch := currentEpoch - 1
    let prevOk := decide (prevTarget * 3 ≥ totalActive * 2)
    let curOk := decide (curTarget * 3 ≥ totalActive * 2)
    -- shift the bits, then set positions 0 and 1
    let b0 := curOk
    let b1 := bits.getD 0 false || prevOk
    let b2 := bits.getD 1 false
    let b3 := bits.getD 2 false
    let curJust := if prevOk then previousEpoch else oldCurJustified
    let curJust := if curOk then currentEpoch else curJust
    let fin := oldFinalized
    let fin := if b1 && b2 && b3 && oldPrevJustified + 3 == currentEpoch then oldPrevJustified else fin
    let fin := if b1 && b2 && oldPrevJustified + 2 == currentEpoch then oldPrevJustified else fin
    let fin := if b0 && b1 && b2 && oldCurJustified + 2 == currentEpoch then oldCurJustified else fin
    let fin := if b0 && b1 && oldCurJustified + 1 == currentEpoch then oldCurJustified else fin
    (oldCurJustified, curJust, fin, [b0, b1, b2, b3])
