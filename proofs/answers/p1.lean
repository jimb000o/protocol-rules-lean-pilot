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

def bytesVal : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * bytesVal bs

theorem bytesVal_scriptBytes (n : Nat) : bytesVal (scriptBytes n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [scriptBytes]
    split
    · split
      · simp [bytesVal]; omega
      · split <;> simp [bytesVal]
    · have := ih (n / 256) (by omega)
      simp only [bytesVal, this]
      omega

theorem scriptBytes_ne_nil (n : Nat) (h : 1 ≤ n) : scriptBytes n ≠ [] := by
  intro e
  have := bytesVal_scriptBytes n
  rw [e] at this
  simp [bytesVal] at this
  omega

theorem p1 : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a < 2 ^ 512 → b < 2 ^ 512 → heightPush a = heightPush b → a = b := by
  intro a b ha hb _ _ h
  unfold heightPush at h
  split at h <;> split at h
  · simp at h; omega
  · have h2 := (List.cons.inj h).2
    exact absurd h2.symm (scriptBytes_ne_nil b hb)
  · have h2 := (List.cons.inj h).2
    exact absurd h2 (scriptBytes_ne_nil a ha)
  · have h2 := (List.cons.inj h).2
    have h3 := congrArg bytesVal h2
    rwa [bytesVal_scriptBytes, bytesVal_scriptBytes] at h3
