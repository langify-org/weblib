#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Weblib jsonSuite store validate greet
lake env lean examples/Json/City.lean
lake env lean examples/Json/Equality.lean
lake env lean examples/JsonRpc/Ping.lean
lake env lean tests/Proofs.lean
python3 tests/jsonrpc/interop.py "$@"
python3 tests/boundaries.py
python3 tests/jsonschema/suite.py
