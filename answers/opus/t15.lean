def t15Alpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def t15Digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- paramname = ALPHA *( ALPHA / DIGIT / "+" / "-" ) -/
def t15NameOk : List Char → Bool
  | [] => false
  | c :: cs => t15Alpha c && cs.all (fun d => t15Alpha d || t15Digit d || d == '+' || d == '-')

/-- the part of paramindex after the ".": NONZERO 0*3DIGIT -/
def t15IndexOk : List Char → Bool
  | [] => false
  | c :: cs => t15Digit c && c != '0' && cs.length ≤ 3 && cs.all t15Digit

/-- Split a key into name and paramindex ("" = empty paramindex); none if it does not fit the grammar. -/
def t15Parse (key : String) : Option (String × String) :=
  let cs := key.toList
  let name := cs.takeWhile (· != '.')
  if !t15NameOk name then none
  else
    match cs.dropWhile (· != '.') with
    | [] => some (String.ofList name, "")
    | _ :: idx => if t15IndexOk idx then some (String.ofList name, String.ofList idx) else none

def t15NoDup : List (String × String) → Bool
  | [] => true
  | p :: ps => !ps.contains p && t15NoDup ps

/-- ZIP 321, acceptance of the parameter keys -/
def t15 (keys : List String) : Bool :=
  match keys.mapM t15Parse with
  | none => false
  | some ps =>
    -- an unrecognized required parameter invalidates the URI
    ps.all (fun p => !("req-".isPrefixOf p.1) || p.1 == "req-asset")
    -- no parameter twice at the same paramindex
    && t15NoDup ps
    -- every used paramindex has an address
    && ps.all (fun p => ps.contains ("address", p.2))
    -- amount and req-asset exclude each other
    && ps.all (fun p => !(p.1 == "amount" && ps.contains ("req-asset", p.2)))
