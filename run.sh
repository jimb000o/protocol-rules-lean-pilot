#!/bin/sh
# One command: fetch the pinned rule texts, check every hash, rebuild the task files, run all answers against the
# reference and against each other, plant mistakes to test the comparison, and check all proofs.
# Needs: python3 (3.10 or later), curl, sha256sum, and Lean 4.37.1 as `lean` or in the variable LEAN.
set -eu
cd "$(dirname "$0")"

mkdir -p cache
source=""
while read -r first second third rest; do
  case "$first" in
    "#")
      if [ "$second" = "source" ]; then source="$third/$rest"; fi
      continue ;;
    "") continue ;;
  esac
  if [ ! -f "cache/$second" ]; then
    curl -fsSL -o "cache/$second" "https://raw.githubusercontent.com/$source/$third"
  fi
  echo "$first  cache/$second" | sha256sum -c - >/dev/null || { echo "HASH MISMATCH: $second"; exit 1; }
done < data-sources.txt
echo "Rule texts: $(grep -c -v -e '^#' data-sources.txt) documents, every SHA-256 as pinned"

python3 -m pilot.rule_texts
python3 -m pilot.compare
python3 -m pilot.compare --planted
python3 -m pilot.pairs
python3 -m pilot.proofs
echo "Details: results/table.md, results/differences.md, results/pairs.md"
