-- BIP 66: strict DER encoding of a signature byte vector (sighash byte included)
def t01 (sig : List Nat) : Bool :=
  let n := sig.length
  let b : Nat → Nat := fun i => sig.getD i 0
  let lenR := b 3
  let sStart := 6 + lenR
  let lenS := b (5 + lenR)
  decide (9 ≤ n) && decide (n ≤ 73) && b 0 == 0x30 && b 1 == n - 3 && b 2 == 2
    && decide (1 ≤ lenR) && decide (1 ≤ lenS) && b (4 + lenR) == 2
    && decide (sStart + lenS = n - 1)
    && decide (b 4 < 128) && (lenR == 1 || b 4 != 0 || decide (128 ≤ b 5))
    && decide (b sStart < 128) && (lenS == 1 || b sStart != 0 || decide (128 ≤ b (sStart + 1)))
