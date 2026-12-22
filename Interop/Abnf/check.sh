if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Set WEBLIB_ABNF_PEER to the Python abnf wheel or use nix develop .#abnf." >&2
  exit 77
fi
lake build abnfSuite WeblibInterop
lake env bash tools/run-lean.sh Interop/Abnf/Generate.lean
