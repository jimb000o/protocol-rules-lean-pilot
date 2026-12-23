def t15Alpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def t15Digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def t15Lower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def t15Name (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: rest =>
    t15Alpha c && rest.all (fun d => t15Alpha d || t15Digit d || d == '+' || d == '-')

/-- The part after the name: empty, or "." NONZERO 0*3DIGIT. -/
def t15Index (cs : List Char) : Bool :=
  match cs with
  | [] => true
  | '.' :: d :: rest =>
    '1' ≤ d && d ≤ '9' && rest.length ≤ 3 && rest.all t15Digit
  | _ => false

/-- Splits a key into (name, index suffix); `none` if it does not fit the grammar.
Names of the grammar's own parameters are ABNF literals, hence case-insensitive. -/
def t15Parse (key : String) : Option (String × String) :=
  let cs := key.toList
  let name := cs.takeWhile (· != '.')
  let idx := cs.drop name.length
  if !(t15Name name && t15Index idx) then none else
  let low := String.ofList (name.map t15Lower)
  let known := ["address", "amount", "req-asset", "memo", "message", "label"]
  let name' := if known.contains low then low else String.ofList name
  some (name', String.ofList idx)

def t15Known (name : String) : Bool :=
  ["address", "amount", "req-asset", "memo", "message", "label"].contains name

def t15NoDup : List (String × String) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && t15NoDup xs

def t15 (keys : List String) : Bool :=
  let parsed := keys.map t15Parse
  if parsed.any Option.isNone then false else
  let ps := parsed.filterMap id
  -- unrecognised required parameters
  let reqOk := ps.all (fun p =>
    t15Known p.1 || !((p.1.toList.take 4).map t15Lower == "req-".toList))
  let addrOk := ps.all (fun p => ps.contains ("address", p.2))
  let assetOk := ps.all (fun p => !(p.1 == "amount" && ps.contains ("req-asset", p.2)))
  reqOk && t15NoDup ps && addrOk && assetOk
