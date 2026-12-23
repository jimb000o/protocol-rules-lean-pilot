/-- Little-endian magnitude bytes of a positive number, with room for the sign bit. -/
partial def t18Bytes (n : Nat) : List Nat :=
  if n < 128 then [n]
  else if n < 256 then [n, 0]
  else (n % 256) :: t18Bytes (n / 256)

def t18 (height : Nat) : List Nat :=
  if 1 ≤ height && height ≤ 16 then [0x50 + height]
  else
    let b := t18Bytes height
    b.length :: b
