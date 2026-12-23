/-- BIP 94, nTime and nBits rules of testnet4 -/
def t19 (height time prevTime prevMTP bits networkBits : Nat) : Bool :=
  if time ≤ prevMTP then false
  else if height % 2016 == 0 then
    bits == networkBits && decide (time + 600 ≥ prevTime)
  else if time > prevTime + 20 * 60 then
    bits == 0x1d00ffff
  else
    bits == networkBits
