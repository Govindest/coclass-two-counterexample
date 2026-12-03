#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
expected_mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$expected_mathlib"
lake env lean --version
lake build
work=$(mktemp -d)
trap 'rm -f "$work/Audit.lean" "$work/output" "$work/expected"; rmdir "$work"' EXIT
cat >"$work/Audit.lean" <<'LEAN'
import Solution
import CyclicNorm
#print axioms CoclassTwo.AllPrime.second_center_counterexample
#print axioms CoclassTwo.OddPrime.family_all_hypotheses
#print axioms CoclassTwo.Classification.cyclicNorm_eq_zero_of_short
LEAN
cat >"$work/expected" <<'LOG'
'CoclassTwo.AllPrime.second_center_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoclassTwo.OddPrime.family_all_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoclassTwo.Classification.cyclicNorm_eq_zero_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
LOG
lake env lean "$work/Audit.lean" | tee "$work/output"
diff -u "$work/expected" "$work/output"
