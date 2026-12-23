-- BIP 54: timestamp rules at period boundaries and coinbase nLockTime / nSequence
def t20 (height time prevTime periodFirstTime cbLockTime cbSequence : Nat) : Bool :=
  let r := height % 2016
  let tsA := r != 0 || decide (prevTime ≤ time + 7200)
  let tsB := r != 2015 || decide (periodFirstTime ≤ time)
  let cb := cbLockTime == height - 1
  let seq := cbSequence != 4294967295
  tsA && tsB && cb && seq
