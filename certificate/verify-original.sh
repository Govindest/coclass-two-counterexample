#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?Pass a built checkout of the pinned FormalConjectures repository}" && pwd)
[[ $(git -C "$fc" rev-parse HEAD) == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAStatements"
cp "$here/original-statement.txt" "$tmp/OMAStatements/S_mo_165301.lean"
cp "$here/CoclassDisproof.lean.txt" "$tmp/Disproof.lean"
printf '\n#print axioms OMA.disproof\n' >> "$tmp/Disproof.lean"
cd "$fc"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$tmp" -o "$tmp/OMAStatements/S_mo_165301.olean" "$tmp/OMAStatements/S_mo_165301.lean"
lake env lean --root="$tmp" "$tmp/Disproof.lean" | tee "$tmp/check.log"
grep -Fq "OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/check.log"
