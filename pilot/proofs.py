"""Checks the eight proofs in proofs/answers against the statements in proofs/problems.

A proof counts if the definitions are unchanged, Lean accepts the file, the proved statement is, fully written
out, the one in the problem file, and only Lean's three standard axioms are used.
"""

import os
from concurrent.futures import ThreadPoolExecutor

from .lean import FORBIDDEN, ROOT, STANDARD_AXIOMS, axioms, run, without_comments

MARK = "-- PROOF"


def check(number):
    name = f"p{number}"
    problem = (ROOT / "proofs" / "problems" / f"{name}.lean").read_text(encoding="utf-8")
    proof = (ROOT / "proofs" / "answers" / f"{name}.lean").read_text(encoding="utf-8")
    title = problem.split("\n", 1)[0].strip("/- ")
    if proof.split(MARK)[0] != problem.split(MARK)[0]:
        return title, "definitions changed"
    if FORBIDDEN.search(without_comments(proof)):
        return title, "forbidden word"
    ask = f"\nset_option pp.all true in\n#check @{name}\n"
    ok_problem, statement = run(f"{name}_problem", problem + ask)
    ok_proof, output = run(f"{name}_proof", proof + ask + f"#print axioms {name}\n")
    if not ok_problem or not ok_proof:
        return title, "Lean does not accept it\n" + output[:500]
    asked = statement[statement.index(f"{name} :") :].strip()
    proved = output[output.index(f"{name} :") : output.rindex(f"'{name}' ")].strip()
    if asked != proved:
        return title, "a different statement"
    if "sorryAx" in output or not axioms(output) <= STANDARD_AXIOMS:
        return title, "uses other axioms"
    return title, None


def main():
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(check, range(1, 9)))
    good = [title for title, problem in results if problem is None]
    print(f"Proofs: {len(good)} of {len(results)} accepted")
    for title, problem in results:
        if problem:
            print(f"  FAILED: {title}: {problem}")
    raise SystemExit(len(good) != len(results))


if __name__ == "__main__":
    main()
