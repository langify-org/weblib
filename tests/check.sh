#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

proofs() {
  lake build Weblib JsonTextLean HtmlLean greet
  lake env python3 -IB tests/standards.py
  lake env lean tests/Proofs.lean
  lake env lean tests/Abnf.lean
  for example in examples/{Html,HtmlSyntax,HtmlParser,Utf8,Uri,JsonPointer,JsonRpc/Ping,JsonSchema/References}.lean \
                 examples/{Porting,Json}/*.lean; do
    lake env lean "$example"
  done
}

e2e() {
  lake build HtmlLean htmlSuite htmlTreeSuite store greet validate pointerSuite documentSuite formatSuite jsonSuite
  python3 -IB Interop/Html/compare.py
  python3 -IB Interop/Html/tree.py
  python3 -I tests/interop.py "$@"
  python3 -I tests/jsonschema/suite.py
}

case "${1:-}" in
  proofs) proofs ;;
  e2e) shift; e2e "$@" ;;
  ""|[0-9]*|-[0-9]*) proofs; e2e "$@" ;;
  *) echo "Usage: bash tests/check.sh [proofs | e2e [seed] | seed]" >&2; exit 2 ;;
esac
