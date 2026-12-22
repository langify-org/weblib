{ pkgs }: {
  packages = [ pkgs.nodejs pkgs.python3 ];
  env.WEBLIB_ABNF_PEER = import ../peers/abnf-2.5.1.nix pkgs;
  env.WEBLIB_SSE_PEER = pkgs.runCommand "eventsource-parser-4.1.3" {
    archive = pkgs.fetchurl {
      url = "https://registry.npmjs.org/eventsource-parser/-/eventsource-parser-4.1.3.tgz";
      hash = "sha256-nSk7NhPX4fv8kJKftC3dGmHfwEqjQqiY4geBVkH4cAY=";
    };
  } ''
    mkdir -p "$out"
    tar xzf "$archive" --strip-components=1 -C "$out" package/dist package/package.json package/LICENSE
  '';
}
