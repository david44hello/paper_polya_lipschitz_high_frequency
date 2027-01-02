#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if [[ ${1:-} == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
if (( $# )); then
    echo "Usage: bash scripts/check.sh [--test]" >&2
    exit 2
fi
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake --no-cache build DrumProof RegistryChallenge
lake env lean PrintAxioms.lean | python3 -B scripts/audit.py
echo 'PASS Build, source scan and 12 axiom reports.'
