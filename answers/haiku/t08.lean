-- BIP 342: decoding a tapscript; returns 1 (OP_SUCCESSx found), 0 (push runs past end), 2 (continue)
def inRange08 (lo hi x : Nat) : Bool := decide (lo ≤ x) && decide (x ≤ hi)

def isOpSuccess08 (op : Nat) : Bool :=
  op == 80 || op == 98 || inRange08 126 129 op || inRange08 131 134 op
    || inRange08 137 138 op || inRange08 141 142 op || inRange08 149 153 op
    || inRange08 187 254 op

partial def t08go (a : Array Nat) (i : Nat) : Nat :=
  if i ≥ a.size then 2
  else
    let op := a.getD i 0
    if isOpSuccess08 op then 1
    else if inRange08 1 75 op then
      (if i + 1 + op > a.size then 0 else t08go a (i + 1 + op))
    else if op == 76 then
      (if i + 1 ≥ a.size then 0
       else
         let len := a.getD (i + 1) 0
         if i + 2 + len > a.size then 0 else t08go a (i + 2 + len))
    else if op == 77 then
      (if i + 2 ≥ a.size then 0
       else
         let len := a.getD (i + 1) 0 + 256 * a.getD (i + 2) 0
         if i + 3 + len > a.size then 0 else t08go a (i + 3 + len))
    else if op == 78 then
      (if i + 4 ≥ a.size then 0
       else
         let len := a.getD (i + 1) 0 + 256 * a.getD (i + 2) 0
           + 65536 * a.getD (i + 3) 0 + 16777216 * a.getD (i + 4) 0
         if i + 5 + len > a.size then 0 else t08go a (i + 5 + len))
    else t08go a (i + 1)

def t08 (script : List Nat) : Nat := t08go script.toArray 0
