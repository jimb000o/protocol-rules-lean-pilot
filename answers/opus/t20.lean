/-- BIP 54, rules on timestamps and on the coinbase transaction -/
def t20 (height time prevTime periodFirstTime cbLockTime cbSequence : Nat) : Bool :=
  (height % 2016 != 0 || decide (time + 7200 ≥ prevTime))
  && (height % 2016 != 2015 || decide (time ≥ periodFirstTime))
  && cbLockTime + 1 == height
  && cbSequence != 0xffffffff
