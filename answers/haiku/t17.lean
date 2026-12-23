-- BIP 9: version bits state of the next block; 0 DEFINED, 1 STARTED, 2 LOCKED_IN, 3 ACTIVE, 4 FAILED
def t17 (bit starttime timeout threshold : Nat) (periods : List (Nat × List (Nat × Nat))) : Nat :=
  periods.foldl
    (fun (s : Nat) (p : Nat × List (Nat × Nat)) =>
      let mtp := p.1
      let signaling := p.2.foldl
        (fun (acc : Nat) (vc : Nat × Nat) =>
          if (vc.1 &&& 0xE0000000) == 0x20000000 && ((vc.1 >>> bit) &&& 1) == 1 then acc + vc.2 else acc)
        0
      if s == 0 then
        (if decide (timeout ≤ mtp) then 4 else if decide (starttime ≤ mtp) then 1 else 0)
      else if s == 1 then
        (if decide (timeout ≤ mtp) then 4 else if decide (threshold ≤ signaling) then 2 else 1)
      else if s == 2 then 3
      else s)
    0
