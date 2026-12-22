if [[ -z ${WEBLIB_ABNF_PEER:-} || -z ${WEBLIB_HTTP_GO:-} || -z ${WEBLIB_HTTP_GUAVA:-} ]]; then
  echo "Use nix develop .#http for the pinned abnf wheel and HTTP peers." >&2
  exit 77
fi
export ABNF_NO_RUST=1
export PYTHONPATH="$WEBLIB_ABNF_PEER"
lake build httpSuite WeblibInterop
if [[ -n ${WEBLIB_HTTP_REPLAY:-} ]]; then
  node Interop/Http/compare.mjs < "$WEBLIB_HTTP_REPLAY"
else
  lake env bash tools/run-lean.sh Interop/Http/Generate.lean | node Interop/Http/compare.mjs
fi
