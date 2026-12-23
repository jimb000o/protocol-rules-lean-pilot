-- BIP 34: coinbase scriptSig prefix encoding the block height (general minimal CScript push)
partial def leBytes18 (h : Nat) : List Nat :=
  if h == 0 then [] else (h % 256) :: leBytes18 (h / 256)

def t18 (height : Nat) : List Nat :=
  let bs := leBytes18 height
  let bs' :=
    match bs.getLast? with
    | some x => if decide (128 ≤ x) then bs ++ [0] else bs
    | none => bs
  bs'.length :: bs'
