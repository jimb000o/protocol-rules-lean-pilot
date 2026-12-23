/-- Minimal little-endian bytes of `n` including a sign bit; `fuel` bounds the number of bytes. -/
def t18Bytes : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else if n < 0x80 then [n]
    else if n < 0x100 then [n, 0]
    else n % 256 :: t18Bytes fuel (n / 256)

/-- BIP 34, prefix of the coinbase scriptSig -/
def t18 (height : Nat) : List Nat :=
  if 1 ≤ height && height ≤ 16 then [0x50 + height]
  else
    let bs := t18Bytes (height.log2 + 1) height
    bs.length :: bs
