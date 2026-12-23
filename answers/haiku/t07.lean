-- BIP 341: structure of a taproot spend (cryptographic checks assumed to pass)
def firstByteIs07 (l : List Nat) (b : Nat) : Bool :=
  match l with
  | x :: _ => x == b
  | [] => false

def sigOk07 (sig : List Nat) : Bool :=
  sig.length == 64 || (sig.length == 65 && [1, 2, 3, 129, 130, 131].contains (sig.getD 64 0))

def t07 (witness : List (List Nat)) : Nat :=
  match witness with
  | [] => 0
  | _ =>
    let annex := decide (2 ≤ witness.length) && (match witness.getLast? with
      | some l => firstByteIs07 l 0x50
      | none => false)
    let w := if annex then witness.dropLast else witness
    match w with
    | [sig] => if sigOk07 sig then 1 else 0
    | _ =>
      match w.reverse with
      | c :: _ :: _ =>
        let cl := c.length
        if decide (33 ≤ cl) && (cl - 33) % 32 == 0 && decide ((cl - 33) / 32 ≤ 128) then
          (if ((c.getD 0 0) &&& 0xfe) == 0xc0 then 2 else 3)
        else 0
      | _ => 0
