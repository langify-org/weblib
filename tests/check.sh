#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Weblib store validate
lake env lean examples/JsonRpc/Ping.lean
lake env lean tests/Proofs.lean
python3 tests/jsonrpc/interop.py "$@"
python3 tests/jsonschema/suite.py
