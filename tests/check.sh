#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Weblib Abnf.Notation Abnf.Decision JsonPointer.Derived documentSuite jsonSuite store validate greet
lake env lean tests/Abnf.lean
lake env lean examples/Utf8.lean
lake env lean examples/Uri.lean
lake env lean examples/Porting/Date.lean
lake env lean examples/Porting/Port.lean
lake env lean examples/JsonPointer.lean
lake env lean examples/Json/City.lean
lake env lean examples/Json/Equality.lean
lake env lean examples/JsonSchema/References.lean
lake env lean examples/JsonRpc/Ping.lean
lake env lean tests/Proofs.lean
python3 tests/jsonrpc/interop.py "$@"
python3 tests/boundaries.py
python3 tests/jsonschema/suite.py
python3 -B tests/jsonschema/document.py
python3 -B tests/jsonschema/formats.py
