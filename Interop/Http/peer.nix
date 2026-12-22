{ pkgs }:
let
  guava = pkgs.fetchurl {
    url = "https://repo.maven.apache.org/maven2/com/google/guava/guava/33.4.8-jre/guava-33.4.8-jre.jar";
    hash = "sha256-89f1f2f9Yi9NRo391pKzpeOQkkbCgBesMmNAXw/mF+0=";
  };
  adapter = pkgs.runCommand "weblib-http-guava" {} ''
    mkdir -p "$out"
    cp ${./Guava.java} Guava.java
    ${pkgs.jdk_headless}/bin/javac -proc:none -cp ${guava} -d "$out" Guava.java
  '';
in {
  packages = [ pkgs.nodejs (pkgs.python3.withPackages (py: [ py.h11 ])) ];
  env.WEBLIB_HTTP_GUAVA = pkgs.writeShellScript "weblib-media-equality" ''
    exec ${pkgs.jdk_headless}/bin/java -cp ${adapter}:${guava} Guava
  '';
  env.WEBLIB_HTTP_GO = pkgs.runCommand "weblib-http-go-${pkgs.go.version}" {
    nativeBuildInputs = [ pkgs.go ];
  } ''
    export GOCACHE="$TMPDIR/cache" GOENV=off GOTOOLCHAIN=local GOPROXY=off CGO_ENABLED=0
    go build -trimpath -o "$out" ${./peer.go}
  '';
  env.WEBLIB_ABNF_PEER = import ../peers/abnf-2.5.1.nix pkgs;
}
