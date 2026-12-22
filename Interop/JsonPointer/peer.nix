{ pkgs }: {
  packages = [ pkgs.nodejs ];
  env.WEBLIB_POINTER_PEER = pkgs.runCommandCC "pointer-keys" { } ''
    $CXX -std=c++17 -I${pkgs.nlohmann_json}/include ${./keys.cpp} -o "$out"
  '';
}
