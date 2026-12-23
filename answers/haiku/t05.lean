-- BIP 113: finality of a transaction using median time past
def insertSorted05 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted05 x ys

def isort05 : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted05 x (isort05 xs)

def t05 (nLockTime height : Nat) (prevTimes : List Nat) (sequences : List Nat) : Bool :=
  let window := prevTimes.take 11
  let sorted := isort05 window
  let n := window.length
  let mtp := sorted.getD (n / 2) 0
  let cutoff := if nLockTime < 500000000 then height else mtp
  nLockTime == 0 || decide (nLockTime < cutoff) || sequences.all (fun s => s == 4294967295)
