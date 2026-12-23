# Turning protocol rules into Lean 4

Each file in `rules/` holds the text of one rule from a public protocol specification, the exact signature
of a Lean 4 function, and what its arguments mean. Write a definition that is **exactly** what the text says,
for every input that fits the description, including the edge cases.

- Write one file per rule, `out/tNN.lean`, holding `def tNN ...` with exactly the given signature and return
  type, plus any helper definitions it needs.
- Plain Lean 4 (core library only, no Mathlib, no `import` lines). It must compile and it must run:
  no `sorry`, no `axiom`, no `noncomputable`. `partial def` is allowed.
- Compile with `/opt/lean/lean-4.37.1-linux/bin/lean out/tNN.lean`. You may test with `#eval`, but remove
  the `#eval` lines at the end.
- Work only from the rule text. Do not use the web, and do not read or write anything outside this folder
  (apart from running that Lean binary).
- If a text leaves something open, choose the reading you think is right and note it in `out/NOTES.md`
  in one line.
