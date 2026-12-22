if [[ -z ${WEBLIB_ABNF_PEER:-} || -z ${WEBLIB_SSE_PEER:-} ]]; then
  echo "Use nix develop for the pinned abnf wheel and eventsource-parser." >&2
  exit 77
fi
lake build sseSuite WeblibInterop
lake env lean --run Interop/Sse/Generate.lean
