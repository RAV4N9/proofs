#!/usr/bin/env bash
# Checks every proof with Lean and runs the programs that test the claims.
#   ./check.sh          everything, a few minutes
#   ./check.sh lean     the proofs only, about a minute
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

for folder in */lean; do
  printf '%s\n' "$folder"
  (cd "$folder" && lake build) >"$work/log" 2>&1 || { cat "$work/log"; exit 1; }
  # Every theorem may rest on Lean's three standard axioms and on nothing else.
  axioms=$(grep -E 'depends on axioms|does not depend on any axioms' "$work/log") || { echo "  no axioms printed"; exit 1; }
  other=$(grep -oE '\[.*\]' <<<"$axioms" | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
  if [ -n "$other" ] || grep -q "declaration uses .sorry" "$work/log"; then echo "  rests on more than the standard axioms: $other"; exit 1; fi
  echo "  $(wc -l <<<"$axioms") theorems checked, standard axioms only"
done
[ "${1:-}" = lean ] && exit

run() { printf '%s\n' "$*"; "$@" >"$work/log" 2>&1 || { tail -20 "$work/log"; exit 1; }; tail -1 "$work/log" | cut -c1-150 | sed 's/^/  /'; }
compile() { "${CXX:-c++}" -O2 -std=c++20 -o "$work/$(basename "$1" .cpp)" "$1"; }

run python3 cloths/programs/count_cloths.py
run python3 cloths/programs/cloth_claims.py
run python3 cloths/programs/load_bearing.py
run python3 cloths/programs/cloth-gcd.py 300 13
run python3 reverse-add-one/programs/reverse_add_one.py
run python3 counting-deck/programs/counting-deck-program.py
run python3 twenty-two-flips/programs/twenty-two-flips-program.py
run python3 dinner-table/programs/dinner.py
run python3 dinner-table/programs/table17.py
run python3 dinner-table/programs/table31.py
run python3 dinner-table/programs/seven.py
compile twenty-two-flips/programs/map_walks.cpp
run "$work/map_walks" 3 22
compile dinner-table/programs/longest.cpp
run "$work/longest" 11 6
"${CXX:-c++}" -O2 -std=c++20 -DN=13 -o "$work/gaps" dinner-table/programs/gaps.cpp
run "$work/gaps" 0 1
"${CXX:-c++}" -O2 -std=c++20 -DN=13 -o "$work/cross" dinner-table/programs/cross.cpp
run "$work/cross" 0 1
compile any-cut/programs/cuts.cpp
run "$work/cuts"
echo "Everything passed."
