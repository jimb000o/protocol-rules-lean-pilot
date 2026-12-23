-- BIP 431: TRUC transaction acceptance (rules 2 to 5)
def t16 (isTruc : Bool) (vsize : Nat) (ancestors : List (Bool × Nat)) : Bool :=
  let r2 := ancestors.all (fun a => a.1 == isTruc)
  let r3 := !isTruc || (decide (ancestors.length ≤ 1) && ancestors.all (fun a => !a.1 || a.2 == 0))
  let r4 := !isTruc || decide (vsize ≤ 10000)
  let r5 := !(isTruc && ancestors.any (fun a => a.1)) || decide (vsize ≤ 1000)
  r2 && r3 && r4 && r5
