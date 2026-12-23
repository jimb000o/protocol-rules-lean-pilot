# Proving facts about protocol rules in Lean 4

Each file in `problems/` holds definitions, one theorem statement and `sorry`. Prove it.

- Write `out/pN.lean`: the problem file with the `sorry` replaced by a proof. Do not change any definition or the
  statement. Put helper definitions and lemmas between the line `-- PROOF` and the theorem.
- Plain Lean 4 (core library only, no Mathlib, no `import` lines). No `sorry`, `axiom`, `native_decide` or `bv_decide`
  in the final proof: `#print axioms` may show only propext, Classical.choice and Quot.sound.
- Check with `/opt/lean/lean-4.37.1-linux/bin/lean out/pN.lean` (each file should check in under a minute).
- Use only this folder and that Lean binary. No web, no other files, no other agents.
- If you believe a statement is false, write `out/pN.md` with a counterexample instead.
- Work on every problem. If one resists after a serious effort, leave your best partial proof in `out/pN.partial.lean`
  and move on.
