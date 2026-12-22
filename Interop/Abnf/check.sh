if [[ -z ${WEBLIB_ABNF_PEER:-} ]]; then
  echo "Set WEBLIB_ABNF_PEER to the Python abnf wheel or use nix develop." >&2
  exit 77
fi
lake build abnfSuite WeblibInterop
lake env lean --run Interop/Abnf/Generate.lean
