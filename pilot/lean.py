"""Runs Lean 4 on generated files."""

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
MODELS = ("opus", "sonnet", "haiku")
RULES = [f"t{i:02}" for i in range(1, 25)]
FORBIDDEN = re.compile(r"\b(sorry|axiom|noncomputable|native_decide|bv_decide|unsafe|import)\b")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def binary():
    path = os.environ.get("LEAN") or shutil.which("lean")
    if not path:
        raise SystemExit("Lean 4 not found. Install it (https://lean-lang.org/install/) or set LEAN=/path/to/lean")
    return path


def run(name, code, timeout=120):
    """Write the code to build/<name>.lean and check it. Returns (ok, output)."""
    BUILD.mkdir(exist_ok=True)
    path = BUILD / f"{name}.lean"
    path.write_text(code, encoding="utf-8")
    try:
        done = subprocess.run([binary(), str(path)], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, f"no result within {timeout} seconds"
    return done.returncode == 0, done.stdout + done.stderr


def without_comments(code):
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    return re.sub(r"--[^\n]*", "", code)


def answer(model, rule):
    code = (ROOT / "answers" / model / f"{rule}.lean").read_text(encoding="utf-8")
    found = FORBIDDEN.search(without_comments(code))
    if found:
        raise SystemExit(f"answers/{model}/{rule}.lean uses {found[1]}")
    return code.rstrip() + "\n"


def signature(rule):
    """The parameters and the result type every answer to this rule must have, from rules.json."""
    entry = json.loads((ROOT / "rules.json").read_text(encoding="utf-8"))[rule]
    names = []
    for group in entry["parameters"].split(") ("):
        left, kind = group.split(" : ", 1)
        names += [(name, kind) for name in left.split()]
    return entry, names


def axioms(output):
    """All axioms named in the output of `#print axioms`."""
    used = set()
    for part in re.findall(r"depends on axioms: \[([^\]]*)\]", output):
        used |= {name.strip() for name in part.split(",")}
    return used
