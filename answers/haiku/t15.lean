-- ZIP 321: whether a list of parameter keys (with paramindex) must not be rejected
def isParamName15 (n : String) : Bool :=
  match n.toList with
  | [] => false
  | c :: cs => (c.isUpper || c.isLower) && cs.all (fun d => d.isUpper || d.isLower || d.isDigit || d == '+' || d == '-')

-- Returns (name, paramindex) where paramindex 0 means no index
def parseKey15 (k : String) : Option (String × Nat) :=
  match k.splitOn "." with
  | [n] => if isParamName15 n then some (n, 0) else none
  | [n, d] =>
    if isParamName15 n && decide (1 ≤ d.length) && decide (d.length ≤ 4) && d.toList.all Char.isDigit
        && (d.toList.head? != some '0') then
      some (n, d.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
    else none
  | _ => none

def nodup15 : List (String × Nat) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodup15 xs

def t15 (keys : List String) : Bool :=
  let parsed := keys.map parseKey15
  if parsed.any Option.isNone then false
  else
    let ps := parsed.filterMap id
    let addrIdx := (ps.filter (fun p => p.1 == "address")).map (fun p => p.2)
    let noDup := nodup15 ps
    let reqOk := ps.all (fun p => !(p.1.startsWith "req-") || p.1 == "req-asset")
    let addrOk := ps.all (fun p => p.1 == "address" || addrIdx.contains p.2)
    let amtOk := ps.all (fun p => !(p.1 == "amount" && ps.contains ("req-asset", p.2)))
    noDup && reqOk && addrOk && amtOk
