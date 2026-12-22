if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Use nix develop .#httptarget for the pinned abnf wheel." >&2
  exit 77
fi
test -f "$WEBLIB_ABNF_PEER"
lake build httpTargetSuite WeblibInterop.Http
lake env bash tools/run-lean.sh Interop/HttpTarget/Generate.lean
