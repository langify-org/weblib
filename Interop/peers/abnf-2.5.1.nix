# Shared immutable artifact. Each consumer opts into its own Python runtime.
pkgs: pkgs.fetchurl {
  url = "https://files.pythonhosted.org/packages/d4/7e/da9a4b954e5ad9ee0d2df2c8b324de4215c939916dfdb385d18c15689738/abnf-2.5.1-py3-none-any.whl";
  hash = "sha256-QBOgPA6/PwkKcrLA2/JMg5vbolkF5p70Jf2VHP2s+Zo=";
}
