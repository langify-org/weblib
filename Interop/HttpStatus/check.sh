if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Use nix develop .#httpstatus for the pinned abnf wheel." >&2
  exit 77
fi
test -f "$WEBLIB_ABNF_PEER"
lake build httpStatusSuite WeblibInterop.Http
lake env bash tools/run-lean.sh Interop/HttpStatus/Generate.lean
