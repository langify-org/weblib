{
  description = "Weblib — formal specifications and theorems for Web standards in Lean 4";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  inputs.lean-nixpkgs.url = "github:NixOS/nixpkgs/67d0f2afb9ccc6780bb52a4c80872775477becc7";

  outputs =
    {
      self,
      nixpkgs,
      lean-nixpkgs,
    }:
    let
      each = nixpkgs.lib.genAttrs [
        "x86_64-linux"
        "aarch64-linux"
      ];
      toolchain = nixpkgs.lib.strings.trim (builtins.readFile ./lean-toolchain);
      leanFor =
        system:
        let
          lean = lean-nixpkgs.legacyPackages.${system}.lean4;
          actual = "leanprover/lean4:v${lean.version}";
        in
        assert nixpkgs.lib.assertMsg (
          actual == toolchain
        ) "lean-nixpkgs provides ${actual}, but lean-toolchain requires ${toolchain}";
        lean;

      tools = system: [
        (leanFor system)
        nixpkgs.legacyPackages.${system}.python3
        nixpkgs.legacyPackages.${system}.nodejs
      ];
    in
    {
      devShells = each (system: {
        default = nixpkgs.legacyPackages.${system}.mkShell { packages = tools system; };
      });

      packages = each (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.stdenv.mkDerivation {
            name = "weblib-examples";
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./implementations
                ./Weblib.lean
                ./Interop/Html
                ./Spec
                ./Impl
                ./Abnf.lean
                ./Abnf
                ./Uri.lean
                ./Uri
                ./Utf8.lean
                ./Utf8
                ./JsonPointer.lean
                ./JsonPointer
                ./JsonText
                ./JsonText.lean
                ./JsonSchema
                ./JsonSchema.lean
                ./JsonRpc
                ./JsonRpc.lean
                ./examples
                ./lean-toolchain
                ./lakefile.toml
                ./lake-manifest.json
                ./tests
                ./tools/standards.py
                ./tools/html_snapshot.py
                ./tools/html_tree_cases.py
                ./docs/standards/sources
                ./docs/standards/claims
              ];
            };
            nativeBuildInputs = tools system;
            buildPhase = ''
              export HOME=$TMPDIR
              lake build Weblib store validate greet
            '';
            WEBLIB_HTML_SUITES = pkgs.linkFarm "html5lib-tokenizer" (
              map (name: {
                inherit name;
                path = pkgs.fetchurl (builtins.fromJSON (
                  builtins.readFile (./tests + "/${name}/upstream.json")
                ));
              }) (builtins.filter (name: name == "html" || pkgs.lib.hasPrefix "html-" name)
                (builtins.attrNames (builtins.readDir ./tests)))
            );
            WEBLIB_HTML_TREES =
              let
                pin = builtins.fromJSON (builtins.readFile ./tests/wpt-html/upstream.json);
              in
              pkgs.linkFarm "wpt-tree-construction" (pkgs.lib.mapAttrsToList (name: sha256: {
                inherit name;
                path = pkgs.fetchurl { url = pin.base + name; inherit sha256; };
              }) pin.files);
            WEBLIB_SCHEMA_SUITE = pkgs.fetchurl (builtins.fromJSON (
              builtins.readFile ./tests/jsonschema/upstream.json
            ));
            doCheck = true;
            checkPhase = "bash tests/check.sh";
            installPhase = ''
              install -Dm755 .lake/build/bin/store $out/bin/store
              install -Dm755 .lake/build/bin/validate $out/bin/validate
              install -Dm755 .lake/build/bin/greet $out/bin/greet
            '';
            meta.mainProgram = "store";
          };
        }
      );
      checks = each (system: {
        interop = self.packages.${system}.default;
      });
    };
}
