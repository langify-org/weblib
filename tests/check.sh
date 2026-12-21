#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build store
lake env lean examples/Ping.lean
lake env lean tests/Proofs.lean
python3 tests/interop.py "$@"
