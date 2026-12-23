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
          peers = import ./Interop { inherit pkgs lean; };
          toolCheck = name: src: inputs: commands:
            pkgs.runCommand "weblib-${name}" { nativeBuildInputs = [ lean ] ++ inputs; } ''
              export HOME=$TMPDIR
              cp -r ${src} work
              chmod -R u+w work
              cd work
              ${prepareLake}
              ${commands}
              touch "$out"
            '';
        in
        assert nixpkgs.lib.assertMsg ("leanprover/lean4:v${lean.version}" == toolchain)
          "lean-nixpkgs provides ${lean.version}, but lean-toolchain requires ${toolchain}";
        {
          devShells = peers.shells // {
            spec = pkgs.mkShell { packages = [ lean ]; };
            default = pkgs.mkShell { packages = [ lean pkgs.curl pkgs.xmlstarlet ]; };
          };

          # A clean checkout with no decision-procedure, example or interop sources.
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
            pkgs.runCommand "weblib-policy" { nativeBuildInputs = [ lean ]; } ''
              export HOME=$TMPDIR
              cd ${source [
                ./tools/Policy.lean ./tools/Tests/Policy.lean ./tools/run-lean.sh ./tools/WeblibAudit.lean ./policy/lean.json ./lakefile.toml ./lake-manifest.json
                (pkgs.lib.fileset.maybeMissing ./lakefile.lean)
              ]}
              # Validate the raw files without letting Lake load the checkout first.
              lean -DwarningAsError=true -Dlinter.redundantVisibility=true -R tools \
                -o "$TMPDIR/Policy.olean" --run tools/Policy.lean
              LEAN_PATH="$TMPDIR" lean -DwarningAsError=true tools/Tests/Policy.lean
              touch "$out"
            '';
          # Keep Markdown edits out of the native build's inputs. Reuse only
          # evidence produced by the very same checked package.
          checks.progress = toolCheck "progress" (source [
            ./lean-toolchain ./lakefile.toml ./lake-manifest.json ./flake.lock ./policy/peers.json
            ./tools/Progress ./tools/ProgressMain.lean ./tools/Markup.lean ./tools/Tests/Progress.lean
            ./standards ./THIRD_PARTY_NOTICES.md ./docs/progress
            ./Spec ./Decide ./WeblibDecide.lean ./Interop ./README.md ./README.ja.md
          ]) [ pkgs.xmlstarlet ] ''
            lake lean tools/Tests/Progress.lean
            lake exe progress check --nix-evidence ${self.packages.${system}.default.evidence}
          '';
          checks.docs = toolCheck "docs" self [] ''
            lake lean tools/Tests/Docs.lean
            lake exe docs
          '';

          packages = peers.packages // {
            default = pkgs.stdenv.mkDerivation (peers.environment // {
              name = "weblib-examples";
              outputs = [ "out" "evidence" ];
              src = source (spec ++ [ ./Decide ./WeblibDecide.lean ./examples ./Interop ./tools/AuditAll.lean ./tools/run-lean.sh ]);
              nativeBuildInputs = [ lean ];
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
        };
      systems = each forSystem;
      output = name: each (system: systems.${system}.${name});
    in {
      devShells = output "devShells";
      packages = output "packages";
      checks = output "checks";
    };
}
