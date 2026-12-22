{ pkgs }: {
  packages = [ pkgs.nodejs pkgs.python3 ];
  env.WEBLIB_ABNF_PEER = import ../peers/abnf-2.5.1.nix pkgs;
  env.WEBLIB_URI_PEER = pkgs.runCommandCC "uri-parts" { buildInputs = [ pkgs.uriparser ]; } ''
    $CXX -std=c++17 -I${pkgs.nlohmann_json}/include ${./peer.cpp} -luriparser -o "$out"
  '';
}
