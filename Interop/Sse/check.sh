if [[ -z ${WEBLIB_ABNF_PEER:-} || -z ${WEBLIB_SSE_PEER:-} ]]; then
  echo "Use nix develop .#sse for the pinned abnf wheel and eventsource-parser." >&2
  exit 77
fi
lake build sseSuite WeblibInterop
lake env bash tools/run-lean.sh Interop/Sse/Generate.lean
