if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Use nix develop .#httprepresentation for the pinned abnf wheel." >&2
  exit 77
fi
test -f "$WEBLIB_ABNF_PEER"
lake build httpRepresentationSuite WeblibInterop.Http
lake env bash tools/run-lean.sh Interop/HttpRepresentation/Generate.lean
