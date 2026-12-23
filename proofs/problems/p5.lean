/- BIP 342: decoding a script in two parts -/
def isSuccess (o : Nat) : Bool :=
  o == 80 || o == 98 || (126 ≤ o && o ≤ 129) || (131 ≤ o && o ≤ 134) || o == 137 || o == 138
    || o == 141 || o == 142 || (149 ≤ o && o ≤ 153) || (187 ≤ o && o ≤ 254)
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs
/-- 0 = fails, 1 = succeeds because of an OP_SUCCESSx, 2 = goes on to the next step -/
def decodeAux : Nat → List Nat → Nat
  | _, [] => 2
  | 0, _ :: _ => 0
  | fuel + 1, o :: rest =>
    if isSuccess o then 1
    else if 1 ≤ o ∧ o ≤ 75 then
      if rest.length < o then 0 else decodeAux fuel (rest.drop o)
    else if 76 ≤ o ∧ o ≤ 78 then
      let w := if o = 76 then 1 else if o = 77 then 2 else 4
      let n := le (rest.take w)
      if rest.length < w ∨ rest.length - w < n then 0 else decodeAux fuel (rest.drop (w + n))
    else decodeAux fuel rest
def decode (s : List Nat) : Nat := decodeAux s.length s

-- PROOF

theorem p5 : ∀ a b : List Nat, (decode a = 2 → decode (a ++ b) = decode b) ∧ (decode a = 1 → decode (a ++ b) = 1) := by
  sorry
