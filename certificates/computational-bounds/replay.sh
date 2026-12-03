#!/usr/bin/env bash
# Replay the shipped certificates. No search, network, or private checkout.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
export ERDOS36_EXPERIMENT_DIR="$root/inputs"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
p=${PYTHON:-python3}
s="$ERDOS36_EXPERIMENT_DIR/.results/certificates/purity/astra-dec03b"
case "${1:-all}" in
  all|lower|upper|coverage) ;;
  *) echo 'Usage: bash replay.sh [all|lower|upper|coverage]' >&2; exit 2 ;;
esac
"$p" -B -c 'import sys; sys.exit(0 if __debug__ else "Python assertions are required")'
case "${1:-all}" in
  all|upper) "$p" -B "$s/upper/verify-final.py" "$s/upper/refit-hend.json" ;;
esac
case "${1:-all}" in
  all|lower)
    "$p" -Bu "$s/cover/replay.py" final-certificate.json --fresh-selected --portable-no-joint ;;
  coverage)
    "$p" -B "$s/cover/replay.py" final-certificate.json --portable-no-joint
    "$p" -B "$s/cover/replay.py" final-certificate.json --negative ;;
esac
