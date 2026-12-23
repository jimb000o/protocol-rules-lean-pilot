def t19 (height time prevTime prevMTP bits networkBits : Nat) : Bool :=
  decide (time > prevMTP) &&
  if height % 2016 == 0 then
    bits == networkBits && decide (time + 600 ≥ prevTime)
  else if time > prevTime + 1200 then
    bits == 0x1d00ffff
  else
    bits == networkBits
