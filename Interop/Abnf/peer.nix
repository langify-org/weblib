{ pkgs }: {
  packages = [ pkgs.nodejs pkgs.python3 ];
  env.WEBLIB_ABNF_PEER = import ../peers/abnf-2.5.1.nix pkgs;
}
