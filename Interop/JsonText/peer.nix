{ pkgs }: {
  packages = [];
  env.WEBLIB_JSON_SUITE = pkgs.runCommand "json-test-suite" {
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
}
