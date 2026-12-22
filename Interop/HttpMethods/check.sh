if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Use nix develop .#httpmethods for the pinned abnf wheel." >&2
  exit 77
fi
test -f "$WEBLIB_ABNF_PEER"
lake build httpMethodsSuite WeblibInterop.Http
lake env bash tools/run-lean.sh Interop/HttpMethods/Generate.lean
