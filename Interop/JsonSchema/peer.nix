{ pkgs }: {
  packages = [ pkgs.nodejs pkgs.gnutar pkgs.gzip ];
  env.WEBLIB_SCHEMA_SUITE = pkgs.fetchurl (builtins.fromJSON (builtins.readFile ./upstream.json));
}
