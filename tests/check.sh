#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Weblib JsonSchemaLean store
lake env lean examples/JsonRpc/Ping.lean
lake env lean tests/jsonrpc/Proofs.lean
python3 tests/jsonrpc/interop.py "$@"
