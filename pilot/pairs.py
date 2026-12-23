"""Are two answers to the same rule the same function?

Each pair of answers ends in one of three ways: an input separates them (from results/comparison.json), a
machine-checked proof shows they are equal for every input, or the pair is open. The proofs are found by one
fixed Lean tactic. This script checks the pairs listed in PROVED again; `--all` tries every pair without a
separating input. Writes results/pairs.md.
"""

import json
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations

from .lean import MODELS, ROOT, RULES, STANDARD_AXIOMS, answer, axioms, run, signature

PROVED = {
    ("opus", "sonnet"): "t02 t03 t06 t07 t09 t12 t16 t19 t23 t24",
    ("opus", "haiku"): "t02 t03 t06 t19 t23 t24",
    ("sonnet", "haiku"): "t02 t03 t04 t06 t19 t20 t23 t24",
}
SECONDS = 60


def prove_equal(job):
    rule, left, right = job
    entry, names = signature(rule)
    parts, definitions = [], []
    for space, model in (("A", left), ("B", right)):
        code = answer(model, rule)
        parts.append(f"namespace {space}\n{code}\nend {space}\n")
        definitions += [f"{space}.{name}" for name in re.findall(r"^(?:partial )?def (\w+)", code, re.M)]
    arguments = " ".join(name for name, _ in names)
    parts.append(
        f"theorem same ({entry['parameters']}) : A.{rule} {arguments} = B.{rule} {arguments} := by\n"
        f"  simp only [{', '.join(definitions)}] <;> grind\n#print axioms same\n"
    )
    ok, output = run(f"pair_{rule}_{left}_{right}", "\n".join(parts), SECONDS)
    return ok and "sorry" not in output and axioms(output) <= STANDARD_AXIOMS


def main():
    comparison = json.loads((ROOT / "results" / "comparison.json").read_text(encoding="utf-8"))
    status, jobs = {}, []
    for left, right in combinations(MODELS, 2):
        for rule in RULES:
            separated = comparison[rule]["pairs of answers that differ"][f"{left} and {right}"]["inputs"]
            status[rule, left, right] = "differ" if separated else "open"
            if not separated and ("--all" in sys.argv or rule in PROVED[left, right].split()):
                jobs.append((rule, left, right))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for job, equal in zip(jobs, pool.map(prove_equal, jobs)):
            if equal:
                status[job] = "equal"
            elif "--all" not in sys.argv:
                raise SystemExit(f"the equality proof for {job} no longer checks")
    pairs = list(combinations(MODELS, 2))
    lines = ["# Pairs of answers", "",
             "equal: proved for every input. differ: an input separates them, see comparison.json. open: no "
             "difference found on the inputs, and the one tactic tried does not prove equality.", "",
             "| | " + " | ".join(f"{a.capitalize()} and {b.capitalize()}" for a, b in pairs) + " |",
             "|---|" + "---|" * len(pairs)]  # fmt: skip
    lines += [f"| {rule} | " + " | ".join(status[rule, a, b] for a, b in pairs) + " |" for rule in RULES]
    (ROOT / "results" / "pairs.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    count = {word: sum(s == word for s in status.values()) for word in ("equal", "differ", "open")}
    print(f"Pairs of answers: {len(status)}. Proved equal: {count['equal']}, "
          f"separated by an input: {count['differ']}, open: {count['open']}")  # fmt: skip


if __name__ == "__main__":
    main()
