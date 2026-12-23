/- BIP 34: two different heights never get the same bytes -/
/-- little-endian bytes of `n` with a sign bit, minimal -/
def scriptBytes (n : Nat) : List Nat :=
  if h : n < 256 then (if n = 0 then [] else if n < 128 then [n] else [n, 0])
  else n % 256 :: scriptBytes (n / 256)
termination_by n
decreasing_by omega
def heightPush (h : Nat) : List Nat :=
  if h ≤ 16 then [0x50 + h] else (scriptBytes h).length :: scriptBytes h

-- PROOF

theorem p1 : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a < 2 ^ 512 → b < 2 ^ 512 → heightPush a = heightPush b → a = b := by
  sorry
