"""Runs every Lean answer on every input and compares it with the Python reference and with the other answers.

Writes results/table.md and results/comparison.json. `--planted` instead plants mistakes in correct answers
and checks that the comparison finds each of them.
"""

import json
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations

from .inputs import chosen_inputs, random_inputs
from .lean import BUILD, MODELS, ROOT, RULES, answer, run, signature
from .reference import REFERENCE

HARNESS = """import Lean
section
{code}
end
open Lean in
def runOne__ (r : Json) : Except String Json := do
{decode}
  return toJson ({rule} {arguments})
open Lean in
def main__ : IO Unit := do
  let text ← IO.FS.readFile "{path}"
  match Json.parse text >>= (·.getArr?) with
  | .error e => throw (IO.userError e)
  | .ok cases => for r in cases do
      match runOne__ r with
      | .ok x => IO.println x.compress
      | .error e => IO.println ("ERR " ++ e)
#eval main__
"""


def nest(values):
    """Lean reads and writes a tuple (a, b, c) as the pairs [a, [b, c]]."""
    return values if len(values) == 2 else [values[0], nest(values[1:])]


def to_lean(rule, case):
    return [[nest(entry) for entry in case[0]]] if rule == "t21" else case


def expected(rule, case):
    value = REFERENCE[rule](*case)
    return nest(value) if rule in ("t23", "t24") else value


def evaluate(rule, code, cases, name):
    """The answer's results on the cases, as JSON-like values."""
    entry, names = signature(rule)
    BUILD.mkdir(exist_ok=True)
    path = BUILD / f"{name}.json"
    path.write_text(json.dumps([to_lean(rule, case) for case in cases], ensure_ascii=False), encoding="utf-8")
    decode = "\n".join(
        f"  let a{i} : {kind} ← fromJson? (← r.getArrVal? {i})" for i, (_, kind) in enumerate(names)
    )
    arguments = " ".join(f"a{i}" for i in range(len(names)))
    ok, output = run(name, HARNESS.format(code=code, decode=decode, rule=rule, arguments=arguments, path=path))
    lines = [line for line in output.split("\n") if line.strip()]
    if not ok or len(lines) != len(cases) or any(line.startswith("ERR") for line in lines):
        raise SystemExit(f"{name}: {len(lines)} results for {len(cases)} inputs\n{output[:800]}")
    return [json.loads(line) for line in lines]


def all_cases():
    chosen = chosen_inputs()
    varied = random_inputs(chosen)
    return chosen, {rule: chosen[rule] + varied[rule] for rule in RULES}


def compare():
    chosen, cases = all_cases()
    jobs = [(rule, model) for rule in RULES for model in MODELS]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        values = dict(
            zip(jobs, pool.map(lambda j: evaluate(j[0], answer(j[1], j[0]), cases[j[0]], f"{j[1]}_{j[0]}"), jobs))
        )
    result = {}
    for rule in RULES:
        key = [expected(rule, case) for case in cases[rule]]
        entry = {"rule": signature(rule)[0]["title"], "chosen inputs": len(chosen[rule]),
                 "random inputs": len(cases[rule]) - len(chosen[rule]), "differs from the reference": {},
                 "pairs of answers that differ": {}}  # fmt: skip

        def differences(left, right):
            found = [i for i in range(len(key)) if left[i] != right[i]]
            if not found:
                return {"inputs": 0}
            first = min(found, key=lambda i: len(json.dumps(cases[rule][i])))
            return {"inputs": len(found), "shortest": cases[rule][first], "results": [left[first], right[first]]}

        for model in MODELS:
            entry["differs from the reference"][model] = differences(values[rule, model], key)
        for a, b in combinations(MODELS, 2):
            entry["pairs of answers that differ"][f"{a} and {b}"] = differences(values[rule, a], values[rule, b])
        result[rule] = entry
    return result


def write(result):
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    (out / "comparison.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    lines = ["# Every answer against the reference", "",
             "Number of inputs on which the answer and the Python reference differ. Written by `run.sh`.", "",
             "| | Rule | Inputs (chosen + random) | " + " | ".join(m.capitalize() for m in MODELS) + " |",
             "|---|---|---|" + "---|" * len(MODELS)]  # fmt: skip
    for rule, entry in result.items():
        counts = [entry["differs from the reference"][m]["inputs"] for m in MODELS]
        lines.append(
            f"| {rule} | {entry['rule']} | {entry['chosen inputs']} + {entry['random inputs']} | "
            + " | ".join(str(c) if c else "0" for c in counts) + " |"
        )  # fmt: skip
    (out / "table.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


# Mistakes planted in Opus answers: (rule, text in the answer, wrong text)
PLANTED = [
    ("t02", "n > nLockTime", "n ≥ nLockTime"),
    ("t04", "512 * n", "500 * n"),
    ("t05", "nLockTime < (if", "nLockTime ≤ (if"),
    ("t06", "l ≤ 40", "l ≤ 41"),
    ("t09", "n < 253", "n ≤ 253"),
    ("t11", "(height + 1)", "height"),
    ("t12", "if rev ≥ 1 then", "if rev ≥ 2 then"),
    ("t13", "blockHeight ≤ nExpiryHeight", "blockHeight < nExpiryHeight"),
    ("t14", "f.length > 8", "f.length > 9"),
    ("t16", "vsize ≤ 1000)", "vsize < 1000)"),
    ("t17", "≥ threshold", "> threshold"),
    ("t19", "20 * 60", "20 * 60 - 1"),
    ("t20", "!= 2015", "!= 2014"),
    ("t21", "prev ≤ 96", "prev ≤ 97"),
    ("t23", "oldPrevJustified + 3", "oldPrevJustified + 4"),
    ("t24", "(balanceToProcess - 1)", "balanceToProcess"),
]


def planted():
    _, cases = all_cases()

    def found(job):
        rule, right, wrong = job
        code = answer("opus", rule)
        if code.count(right) != 1:
            raise SystemExit(f"{rule}: the text to change occurs {code.count(right)} times")
        got = evaluate(rule, code.replace(right, wrong), cases[rule], f"planted_{rule}")
        return sum(a != expected(rule, case) for a, case in zip(got, cases[rule]))

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        counts = list(pool.map(found, PLANTED))
    missed = [job for job, count in zip(PLANTED, counts) if not count]
    print(f"Planted mistakes: {len(PLANTED) - len(missed)} of {len(PLANTED)} found")
    for rule, right, wrong in missed:
        print(f"  NOT FOUND: {rule}, {right} -> {wrong}")
    return not missed


def main():
    if "--planted" in sys.argv:
        raise SystemExit(0 if planted() else 1)
    result = compare()
    write(result)
    total = sum(e["chosen inputs"] + e["random inputs"] for e in result.values())
    print(f"Answers: {len(MODELS) * len(RULES)}, all compile. Different inputs: {total}")
    for model in MODELS:
        off = [r for r, e in result.items() if e["differs from the reference"][model]["inputs"]]
        print(f"  {model}: agrees with the reference on {len(RULES) - len(off)} of {len(RULES)} rules"
              + (f", differs on {', '.join(off)}" if off else ""))  # fmt: skip


if __name__ == "__main__":
    main()
