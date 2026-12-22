if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Use nix develop .#httperror for the pinned abnf wheel." >&2
  exit 77
fi
test -f "$WEBLIB_ABNF_PEER"
lake build httpErrorSuite WeblibInterop.Http
lake env bash tools/run-lean.sh Interop/HttpError/Generate.lean
