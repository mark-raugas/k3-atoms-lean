#!/usr/bin/env bash
# Axiom check for the K3Atoms library.
# Prints the axioms of every declaration in K3Atoms.* and ends with OK, or with the
# declarations that use sorryAx or anything beyond propext, Classical.choice, Quot.sound.
# Exit status 0 iff OK.  Usage (from anywhere):  scripts/check_axioms.sh
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
if ! lake build K3Atoms >/dev/null 2>&1; then
  echo "lake build K3Atoms failed"; exit 2
fi
out="$(lake env lean scripts/CheckAxioms.lean 2>&1)"
status=$?
# drop lake's remote-URL notices and Lean's "file:line:col: info: " prefixes
printf '%s\n' "$out" \
  | grep -v -e 'remote URL changed' -e '^  old: ' -e '^  new: ' \
  | sed -E 's/^[^ ]*CheckAxioms\.lean:[0-9]+:[0-9]+: info: //'
if [ $status -ne 0 ]; then echo "lean exited with status $status"; exit 2; fi
printf '%s\n' "$out" | grep -q 'in K3Atoms\.\*: OK$'
