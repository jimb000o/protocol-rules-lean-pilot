-- BIP 94: testnet4 block time and nBits rules
def t19 (height time prevTime prevMTP bits networkBits : Nat) : Bool :=
  let mtpOk := decide (prevMTP < time)
  if height % 2016 == 0 then
    mtpOk && decide (prevTime ≤ time + 600) && bits == networkBits
  else if decide (prevTime + 1200 < time) then
    mtpOk && bits == 0x1d00ffff
  else
    mtpOk && bits == networkBits
