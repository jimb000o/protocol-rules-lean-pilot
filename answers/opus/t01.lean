/-- DER INTEGER content rules: non-empty, not negative (top bit clear), and no superfluous leading null byte. -/
def t01IntOk (v : List Nat) : Bool :=
  match v with
  | [] => false
  | [a] => a < 0x80
  | a :: b :: _ => a < 0x80 && !(a == 0 && b < 0x80)

/-- BIP 66: 0x30 [total-length] 0x02 [R-length] [R] 0x02 [S-length] [S] [sighash] -/
def t01 (sig : List Nat) : Bool :=
  let n := sig.length
  if n < 9 || n > 73 then false
  else
    match sig with
    | 0x30 :: total :: 0x02 :: lenR :: rest =>
      -- total-length covers everything after itself except the sighash byte
      if total != n - 3 then false
      else if rest.length < lenR then false
      else
        let r := rest.take lenR
        match rest.drop lenR with
        | 0x02 :: lenS :: rest2 =>
          -- exactly S and the one sighash byte remain
          if rest2.length != lenS + 1 then false
          else t01IntOk r && t01IntOk (rest2.take lenS)
        | _ => false
    | _ => false
