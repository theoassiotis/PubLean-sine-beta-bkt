#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 verification/check.py
flags=()
case "${1:-}" in
  "") ;;
  --independent) flags=(--paranoid) ;;
  *) echo "Usage: scripts/verify-comparator.sh [--independent]" >&2; exit 2 ;;
esac
[[ $(uname -s) == Linux ]]
command -v bwrap >/dev/null
ulimit -s 65536
cores=$(python3 - <<'PY'
import os
from pathlib import Path
cpus=sorted(os.sched_getaffinity(0))
n=min(len(cpus),4)
p=Path('/sys/fs/cgroup/cpu.max')
if p.is_file():
    quota,period=p.read_text().split()
    if quota!='max': n=min(n,max(1,int(quota)//int(period)))
print(','.join(map(str,cpus[:n])))
PY
)
logs=.lake/release-verification
mkdir -p "$logs"
sandbox=()
if [[ ! -d /run/user ]]; then
  sandbox=(bwrap --ro-bind / / --bind "$PWD" "$PWD" --tmpfs /run --dir /run/user --tmpfs /tmp
    --dev /dev --proc /proc --die-with-parent --chdir "$PWD" --)
fi
unset TMPDIR
for suite in Main Fourier Phase Continuation; do
  status=0
  taskset -c "$cores" "${sandbox[@]}" lake comparator "${flags[@]}" \
    --config "comparators/Comparator/$suite/comparator.json" > "$logs/$suite-comparator.log" 2>&1 || status=$?
  printf '%s\n' "$status" > "$logs/$suite-comparator.status"
  cat "$logs/$suite-comparator.log"
  if (( status )); then exit "$status"; fi
done
