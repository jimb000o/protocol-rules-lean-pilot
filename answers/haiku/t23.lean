-- Ethereum (phase0) process_justification_and_finalization, checkpoints as epochs only
def t23 (currentEpoch oldPrevJustified oldCurJustified oldFinalized : Nat) (bits : List Bool) (totalActive prevTarget curTarget : Nat) : Nat × Nat × Nat × List Bool :=
  if decide (currentEpoch ≤ 1) then (oldPrevJustified, oldCurJustified, oldFinalized, bits)
  else
    let b0 := bits.getD 0 false
    let b1 := bits.getD 1 false
    let b2 := bits.getD 2 false
    let prevOK := decide (totalActive * 2 ≤ prevTarget * 3)
    let curOK := decide (totalActive * 2 ≤ curTarget * 3)
    let newPrev := oldCurJustified
    let newCur := if curOK then currentEpoch else if prevOK then currentEpoch - 1 else oldCurJustified
    let n0 := curOK
    let n1 := b0 || prevOK
    let n2 := b1
    let n3 := b2
    let fin1 := if n1 && n2 && n3 && decide (oldPrevJustified + 3 = currentEpoch) then oldPrevJustified else oldFinalized
    let fin2 := if n1 && n2 && decide (oldPrevJustified + 2 = currentEpoch) then oldPrevJustified else fin1
    let fin3 := if n0 && n1 && n2 && decide (oldCurJustified + 2 = currentEpoch) then oldCurJustified else fin2
    let fin4 := if n0 && n1 && decide (oldCurJustified + 1 = currentEpoch) then oldCurJustified else fin3
    (newPrev, newCur, fin4, [n0, n1, n2, n3])
