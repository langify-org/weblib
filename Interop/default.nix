# Mirror WeblibTest's discovery. Even a full comparison run gives each
# check.sh its own PATH and fixtures, without combining peer environments.
{ pkgs, lean }:
let
  inherit (pkgs) lib;
  suites = lib.filterAttrs (name: kind:
    kind == "directory" && builtins.pathExists (./. + "/${name}/check.sh")
  ) (builtins.readDir ./.);
  peers = builtins.mapAttrs (name: _:
    { env = {}; } // import (./. + "/${name}/peer.nix") { inherit pkgs; }
  ) suites;
  common = [ lean pkgs.bash pkgs.coreutils ];
  runners = pkgs.linkFarm "weblib-peers" (lib.mapAttrsToList (name: peer: {
    inherit name;
    path = pkgs.writeShellScript "weblib-${name}" ''
      export PATH=${lib.makeBinPath (common ++ peer.packages)}
      ${lib.concatStringsSep "\n" (lib.mapAttrsToList (key: value:
        "export ${key}=${lib.escapeShellArg value}"
      ) peer.env)}
      exec bash -euo pipefail "$@"
    '';
  }) peers);
  environment = { WEBLIB_PEERS = runners; };
  byName = make: lib.mapAttrs' (name: peer: lib.nameValuePair (lib.toLower name) (make name peer)) peers;
  command = name: env: packages: pkgs.writeShellApplication {
    name = "weblib-${name}";
    runtimeInputs = common ++ packages;
    runtimeEnv = env;
    text = ''exec lake test -- ${lib.escapeShellArg name}'';
  };
in {
  inherit environment;
  shells = byName (_: peer: pkgs.mkShell (peer.env // { packages = common ++ peer.packages; })) // {
    interop = pkgs.mkShell (environment // { packages = common; });
  };
  packages = byName (name: peer: command name peer.env peer.packages) // {
    coverage = command "interop" environment [];
  };
}
