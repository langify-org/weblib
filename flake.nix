{
  description = "Weblib — formal specifications and theorems for Web standards in Lean 4";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  inputs.lean-nixpkgs.url = "github:NixOS/nixpkgs/67d0f2afb9ccc6780bb52a4c80872775477becc7";

  outputs = { self, nixpkgs, lean-nixpkgs }:
    let
      each = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" ];
      forSystem = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          lean = lean-nixpkgs.legacyPackages.${system}.lean4;
          toolchain = nixpkgs.lib.strings.trim (builtins.readFile ./lean-toolchain);
          spec = [
            ./lean-toolchain ./lakefile.toml ./lake-manifest.json ./policy/lean.json ./LICENSE ./THIRD_PARTY_NOTICES.md
            ./Weblib.lean ./Spec
            ./tools/WeblibTest.lean ./tools/WeblibAudit.lean ./tools/Audit.lean
          ];
          source = paths: pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions paths;
          };
          # Lake normally clones Git dependencies. In a sandbox, give it writable
          # copies of the reviewed sources and keep the committed lock intact.
          reviewed = builtins.fromJSON (builtins.readFile ./policy/lean.json);
          manifest = builtins.fromJSON (builtins.readFile ./lake-manifest.json);
          # Preserve Lake's serialized name, but use the unescaped package directory.
          pathOverride = pkg:
            let quoted = builtins.match "«([^«»]+)»" pkg.name;
                dirName = if quoted == null then pkg.name else builtins.head quoted;
            in {
              inherit (pkg) name inherited configFile;
              type = "path";
              dir = ".lake/packages/${dirName}";
            };
          overrides = pkgs.writeText "package-overrides.json" (builtins.toJSON {
            inherit (manifest) version;
            packages = map pathOverride manifest.packages;
          });
          # Fixed-output paths must change even when an update leaves the old hash.
          fetchReviewed = pkg:
            let parts = pkgs.lib.splitString "/" pkg.repo;
            in pkgs.fetchFromGitHub rec {
              name = "${owner}-${repo}-${pkg.rev}";
              owner = builtins.head parts;
              repo = builtins.elemAt parts 1;
              inherit (pkg) rev hash;
            };
          prepareLake = pkgs.lib.optionalString (reviewed != []) (''
            mkdir -p .lake/packages
            cp ${overrides} .lake/package-overrides.json
          '' + pkgs.lib.concatMapStrings (pkg:
            let src = fetchReviewed pkg;
            in ''
              cp -r ${src} .lake/packages/${pkgs.lib.escapeShellArg pkg.name}
              chmod -R u+w .lake/packages/${pkgs.lib.escapeShellArg pkg.name}
            '') reviewed);
          tools = [ lean pkgs.python3 pkgs.nodejs pkgs.gnutar pkgs.gzip pkgs.bash ];
          fixtures = {
            WEBLIB_ABNF_PEER = pkgs.fetchurl {
              url = "https://files.pythonhosted.org/packages/d4/7e/da9a4b954e5ad9ee0d2df2c8b324de4215c939916dfdb385d18c15689738/abnf-2.5.1-py3-none-any.whl";
              hash = "sha256-QBOgPA6/PwkKcrLA2/JMg5vbolkF5p70Jf2VHP2s+Zo=";
            };
            WEBLIB_SSE_PEER = pkgs.runCommand "eventsource-parser-4.1.3" {
              archive = pkgs.fetchurl {
                url = "https://registry.npmjs.org/eventsource-parser/-/eventsource-parser-4.1.3.tgz";
                hash = "sha256-nSk7NhPX4fv8kJKftC3dGmHfwEqjQqiY4geBVkH4cAY=";
              };
            } ''
              mkdir -p "$out"
              tar xzf "$archive" --strip-components=1 -C "$out" package/dist package/package.json package/LICENSE
            '';
            WEBLIB_URI_PEER = pkgs.runCommandCC "uri-parts" { buildInputs = [ pkgs.uriparser ]; } ''
              $CXX -std=c++17 -I${pkgs.nlohmann_json}/include ${./Interop/Uri/peer.cpp} -luriparser -o "$out"
            '';
            WEBLIB_POINTER_PEER = pkgs.runCommandCC "pointer-keys" { } ''
              $CXX -std=c++17 -I${pkgs.nlohmann_json}/include ${./Interop/JsonPointer/keys.cpp} -o "$out"
            '';
            WEBLIB_SCHEMA_SUITE = pkgs.fetchurl (builtins.fromJSON (
              builtins.readFile ./Interop/JsonSchema/upstream.json
            ));
            WEBLIB_JSON_SUITE = pkgs.runCommand "json-test-suite" {
              archive = pkgs.fetchurl {
                name = "source";
                url = "https://codeload.github.com/nst/JSONTestSuite/tar.gz/1ef36fa01286573e846ac449e8683f8833c5b26a";
                hash = "sha256-Mqsvs3zCZnnb2RZNu3BTvO8QE0ZD1TywzvRd52gNzcw=";
              };
            } ''
              mkdir "$out"
              tar xzf "$archive" --strip-components=1 -C "$out" --wildcards --no-wildcards-match-slash '*/LICENSE'
              tar xzf "$archive" --strip-components=2 -C "$out" --wildcards '*/test_parsing/*'
            '';
          };
          compare = subject: pkgs.writeShellApplication {
            name = "weblib-${subject}";
            runtimeInputs = tools;
            runtimeEnv = if subject == "JsonSchema" then { inherit (fixtures) WEBLIB_SCHEMA_SUITE; } else fixtures;
            text = ''exec lake test -- ${subject}'';
          };
        in
        assert nixpkgs.lib.assertMsg ("leanprover/lean4:v${lean.version}" == toolchain)
          "lean-nixpkgs provides ${lean.version}, but lean-toolchain requires ${toolchain}";
        {
          devShells.spec = pkgs.mkShell { packages = [ lean ]; };
          devShells.default = pkgs.mkShell (fixtures // {
            packages = tools ++ [ pkgs.curl pkgs.xmlstarlet ];
          });

          # A clean checkout with no implementation, example or interop sources.
          checks.spec = pkgs.runCommand "weblib-spec" { nativeBuildInputs = [ lean ]; } ''
            export HOME=$TMPDIR
            cp -r ${source spec} work
            chmod -R u+w work
            cd work
            ${prepareLake}
            lake test -- spec
            touch "$out"
          '';
          checks.references = pkgs.runCommand "weblib-references" { nativeBuildInputs = [ lean ]; } ''
            cd ${source [ ./docs/standards/references.json ./tools/roots.json ./tools/References.lean ./tools/run-lean.sh ]}
            bash tools/run-lean.sh tools/References.lean check
            touch "$out"
          '';
          checks.interop = self.packages.${system}.default;
          checks.policy =
            let
              escaped = pathOverride {
                name = "«test-dep»";
                inherited = false;
                configFile = "lakefile.toml";
              };
              # Evaluate paths only. No network access or real dependency is needed.
              probe = rev: (fetchReviewed {
                repo = "example/parser";
                hash = pkgs.lib.fakeHash;
                inherit rev;
              }).outPath;
            in assert pkgs.lib.assertMsg
              (escaped.name == "«test-dep»" && escaped.dir == ".lake/packages/test-dep")
              "Lake overrides must preserve escaped names and use raw directory names";
            assert pkgs.lib.assertMsg
              (probe "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" != probe "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab")
              "Changing a reviewed revision must invalidate the old fixed-output path";
            pkgs.runCommand "weblib-policy" { nativeBuildInputs = [ lean pkgs.python3 ]; } ''
              export HOME=$TMPDIR
              cd ${source [
                ./tools/policy ./tools/run-lean.sh ./tools/WeblibAudit.lean ./policy/lean.json ./lakefile.toml ./lake-manifest.json
                (pkgs.lib.fileset.maybeMissing ./lakefile.lean)
              ]}
              python3 tools/policy/check.py
              python3 -m unittest discover -s tools/policy
              touch "$out"
            '';
          # Keep Markdown edits out of the native build's inputs. Reuse only
          # evidence produced by the very same checked package.
          checks.progress = pkgs.runCommand "weblib-progress" { nativeBuildInputs = [ pkgs.python3 ]; } ''
            cd ${source [ ./tools/progress ./standards ./THIRD_PARTY_NOTICES.md ./docs/progress ./Spec ./Impl ./Interop ./README.md ./README.ja.md ]}
            python3 -m unittest discover -s tools/progress
            python3 tools/progress check --nix-evidence ${self.packages.${system}.default.evidence}
            touch "$out"
          '';
          checks.docs = pkgs.runCommand "weblib-docs" { nativeBuildInputs = [ pkgs.python3 ]; } ''
            cd ${self}
            python3 -m unittest discover -s tools/docs
            python3 tools/docs/check.py
            touch "$out"
          '';

          packages.coverage = compare "interop";
          packages.jsonschema = compare "JsonSchema";
          packages.default = pkgs.stdenv.mkDerivation (fixtures // {
            name = "weblib-examples";
            outputs = [ "out" "evidence" ];
            src = source (spec ++ [ ./Impl ./examples ./Interop ./tools/AuditAll.lean ./tools/run-lean.sh ]);
            nativeBuildInputs = tools;
            buildPhase = ''
              export HOME=$TMPDIR
              ${prepareLake}
              lake build Weblib store validate greet
            '';
            doCheck = true;
            checkPhase = ''
              mkdir -p "$evidence"
              WEBLIB_EVIDENCE="$evidence/lean.json" lake test -- proofs
              WEBLIB_SEED=20261221 WEBLIB_OBSERVATIONS="$evidence/observations.jsonl" \
                lake test -- interop > "$evidence/suites.md"
              cat "$evidence/suites.md"
            '';
            installPhase = ''
              install -Dm644 -t "$out/share/doc/weblib" LICENSE THIRD_PARTY_NOTICES.md
              for name in store validate greet; do
                install -Dm755 ".lake/build/bin/$name" "$out/bin/$name"
              done
            '';
            meta.mainProgram = "store";
          });
        };
      systems = each forSystem;
      output = name: each (system: systems.${system}.${name});
    in {
      devShells = output "devShells";
      packages = output "packages";
      checks = output "checks";
    };
}
