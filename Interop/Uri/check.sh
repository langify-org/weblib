if [[ -z ${WEBLIB_ABNF_PEER:-} || -z ${WEBLIB_URI_PEER:-} ]]; then
  echo "Use nix develop for the pinned abnf wheel and uriparser adapter." >&2
  exit 77
fi
lake build uriSuite WeblibInterop
lake env lean --run Interop/Uri/Generate.lean
