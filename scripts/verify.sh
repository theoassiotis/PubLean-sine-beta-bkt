#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 verification/check.py
logs=.lake/release-verification
mkdir -p "$logs"
record() {
  local name=$1 status
  shift
  if "$@" > "$logs/$name.log" 2>&1; then status=0; else status=$?; fi
  printf '%s\n' "$status" > "$logs/$name.status"
  cat "$logs/$name.log"
  return "$status"
}
record build lake build
for suite in Main Fourier Phase Continuation; do
  record "$suite-solution" lake build "+Comparator.$suite.Solution"
done
record axioms lake env lean verification/Check.lean
python3 verification/check.py --axiom-log "$logs/axioms.log"
