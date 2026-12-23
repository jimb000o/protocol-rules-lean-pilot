def t20 (height time prevTime periodFirstTime cbLockTime cbSequence : Nat) : Bool :=
  (height % 2016 != 0 || decide (time + 7200 ≥ prevTime)) &&
  (height % 2016 != 2015 || decide (time ≥ periodFirstTime)) &&
  cbLockTime == height - 1 &&
  cbSequence != 0xffffffff
