"""Exercise both the package lock and the compiled Lean import/axiom boundary."""
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from check import ROOT, check, read, validate


class DependencyPolicy(unittest.TestCase):
    def setUp(self):
        url = "https://github.com/example/parser"
        rev = "a" * 40
        self.req = dict(name="parser", git=url, rev=rev)
        self.pkg = dict(name="parser", url=url, type="git", configFile="lakefile.toml",
                        inherited=False, rev=rev, inputRev=rev)
        self.review = dict(name="parser", repo="example/parser", rev=rev, hash="sha256-" + "A"*43 + "=",
                           license="MIT", reason="Parsing", spec=["Parser.Read"], impl=[])
        self.config = dict(name="weblib", require=[self.req])
        self.manifest = dict(name="weblib", packagesDir=".lake/packages", lakeDir=".lake", packages=[self.pkg])
        self.reviews = [self.review]

    def check(self):
        validate(self.config, self.manifest, self.reviews)

    def test_escaped_lock_names(self):
        self.req["name"] = self.review["name"] = "test-dep"
        self.pkg["name"] = "«test-dep»"
        self.check()
        self.manifest["packages"].append(dict(self.pkg, name="test-dep"))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.check()
        self.manifest["packages"].pop()
        for bad in ("«test-dep", "test-dep»", "«../test-dep»", "««test-dep»»"):
            self.pkg["name"] = bad
            with self.assertRaisesRegex(ValueError, "invalid"):
                self.check()
        self.pkg["name"] = self.review["name"] = "«test-dep»"
        with self.assertRaisesRegex(ValueError, "invalid"):
            self.check()

    def test_review_includes_locked_transitive_packages(self):
        self.check()
        self.manifest["packages"].append(dict(self.pkg, name="«other-dep»", inherited=True,
                                              url="https://github.com/other/dep", inputRev="main"))
        with self.assertRaisesRegex(ValueError, "dep"):
            self.check()
        extra = dict(self.review, name="other-dep", repo="other/dep", spec=[])
        self.reviews.append(extra)
        self.check()
        extra["impl"] = ["Dep"]
        with self.assertRaisesRegex(ValueError, "direct dependency"):
            self.check()

    def test_changed_or_floating_sources(self):
        for row, key, replacement in [
            (self.req, "rev", "main"), (self.req, "git", "https://github.com/other/parser"),
            (self.pkg, "rev", "b"*40), (self.pkg, "url", self.pkg["url"] + "-copy"),
            (self.pkg, "type", "path"), (self.pkg, "inherited", True),
            (self.review, "rev", "main"), (self.review, "hash", ""), (self.review, "license", " "),
        ]:
            with self.subTest(field=key, replacement=replacement):
                original = row[key]
                row[key] = replacement
                with self.assertRaises(ValueError):
                    self.check()
                row[key] = original

    def test_stale_duplicate_and_broad_grants(self):
        for modules in [["Parser.*"], ["Std.Fake"], ["Parser", "Parser"]]:
            self.review["spec"] = modules
            with self.assertRaises(ValueError):
                self.check()
        self.review["spec"] = []
        self.reviews.append(self.review)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.check()
        self.reviews.clear()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check()

    def test_duplicate_json_keys(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "reviews.json"
            path.write_text('[{"spec": [], "spec": ["Other"]}]')
            with self.assertRaisesRegex(ValueError, "duplicate"):
                read(path)

    def test_reject_local_source_overrides(self):
        self.config["packagesDir"] = "other"
        with self.assertRaisesRegex(ValueError, "directories"):
            self.check()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / ".lake").mkdir()
            (root / ".lake/package-overrides.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "overrides"):
                check(root)

    def test_unlocked_and_stale_packages(self):
        self.manifest["packages"].clear()
        with self.assertRaisesRegex(ValueError, "stale"):
            self.check()
        self.reviews.clear()
        with self.assertRaisesRegex(ValueError, "unlocked"):
            self.check()
        self.config["require"].clear()
        self.check()


class LeanScriptPolicy(unittest.TestCase):
    def test_standalone_warnings_are_fatal(self):
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "Probe.lean"
            for declaration, diagnostic in [
                ("def value : Nat := 1", None),
                ("def value (unused : Nat) := 1", "linter.unusedVariables"),
                ("public def value := 1", "linter.redundantVisibility"),
            ]:
                with self.subTest(declaration=declaration):
                    script.write_text(declaration + "\ndef main : IO Unit := pure ()\n")
                    result = subprocess.run(["bash", ROOT / "tools/run-lean.sh", script],
                                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                    if diagnostic is None:
                        self.assertEqual(result.returncode, 0, result.stdout)
                    else:
                        self.assertNotEqual(result.returncode, 0, result.stdout)
                        self.assertIn(diagnostic, result.stdout)


class LeanImportPolicy(unittest.TestCase):
    """Compile tiny modules in isolation. Never load these fixtures into Weblib."""

    @classmethod
    def setUpClass(cls):
        workspace = tempfile.TemporaryDirectory()
        cls.addClassCleanup(workspace.cleanup)
        cls.root = Path(workspace.name)
        for folder in ("Spec", "Impl", "policy"):
            (cls.root / folder).mkdir()
        cls.build = cls.root / ".lake/build/lib/lean"
        cls.build.mkdir(parents=True)
        peer = cls.root / ".lake/packages/example/.lake/build/lib/lean"
        peer.mkdir(parents=True)
        cls.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (cls.build, peer))))
        shutil.copy(ROOT / "tools/WeblibAudit.lean", cls.root)
        cls.compile("WeblibAudit")
        cls.compile("Peer", "axiom assumptionFromPeer : False\ntheorem viaPeer : False := assumptionFromPeer", peer)
        cls.compile("Reference", "import Peer")
        (cls.root / "Impl/Reference.lean").touch()
        cls.compile("Greeting", "import Reference")
        (cls.root / "Audit.lean").write_text(
            "import Weblib\nimport Greeting\nimport WeblibAudit\nrun_cmd WeblibAudit.check true\n")

    @classmethod
    def compile(cls, name, code=None, output=None):
        if code is not None:
            (cls.root / f"{name}.lean").write_text(code + "\n")
        target = (output or cls.build) / f"{name}.olean"
        result = subprocess.run(["lean", "-o", target, f"{name}.lean"], cwd=cls.root,
                                env=cls.env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise AssertionError(result.stdout)

    def audit(self, code, error=None, spec=(), impl=("Peer",), package="example", shadow=None):
        self.compile("Weblib", code)
        reviews = [dict(name=package, spec=spec, impl=impl)]
        (self.root / "policy/lean.json").write_text(json.dumps(reviews))
        env = self.env
        if shadow:
            shutil.copy(self.build / shadow.name, shadow)
            env = dict(env, LEAN_PATH=str(shadow.parent) + os.pathsep + env["LEAN_PATH"])
        result = subprocess.run(["lean", "Audit.lean"], cwd=self.root, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(error, result.stdout)

    def test_layer_permissions_and_package_identity(self):
        self.audit("import Peer", spec=["Peer"])
        self.audit("import Peer", "Spec module Weblib imports unapproved module Peer")
        self.audit("import Reference", "unapproved module Reference")
        self.audit("import Peer", "Impl module Reference imports unapproved module Peer", spec=["Peer"], impl=[])
        self.audit("import Peer", "outside the reviewed location", spec=["Peer"], package="wrong")
        self.audit("def x := 1", "unused Spec import permission", spec=["Peer"])

    def test_shadowed_local_modules_and_entry_points(self):
        for name in ("Weblib", "Reference", "Greeting", "WeblibAudit"):
            with self.subTest(module=name), tempfile.TemporaryDirectory() as shadow_dir:
                self.audit("def x := 1", f"{name} resolves to", shadow=Path(shadow_dir) / f"{name}.olean")

    def test_transitive_axioms_and_placeholders(self):
        self.audit("import Peer\ntheorem leak : False := viaPeer", "depends on assumptionFromPeer", spec=["Peer"])
        self.audit("theorem gap : False := by sorry", "depends on sorryAx")
