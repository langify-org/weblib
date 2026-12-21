"""Check reviewed Lake sources before running builds. Uses Python 3.11+."""
import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REV = re.compile(r"[0-9a-f]{40}")
PACKAGE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    def unique(items):
        require(len(dict(items)) == len(items), f"{path}: duplicate JSON key")
        return dict(items)

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def packages(entries, source, *, manifest=False):
    require(isinstance(entries, list), f"{source}: expected a package list")
    result = {}
    for row in entries:
        name = row["name"]
        require(isinstance(name, str), f"{source}: expected a package name")
        # Lake prints escaped Lean identifiers in the lock, but uses raw directory names.
        if manifest and name.startswith("«") and name.endswith("»"):
            name = name[1:-1]
        require(PACKAGE.fullmatch(name) and name not in result, f"{source}: invalid or duplicate package {name}")
        result[name] = row
    return result


def validate(config, manifest, reviews):
    direct = packages(config.get("require", []), "lakefile.toml")
    locked = packages(manifest["packages"], "lake-manifest.json", manifest=True)
    approved = packages(reviews, "policy/lean.json")
    require(config["name"] == manifest["name"] == "weblib", "wrong root package")
    require(config.get("packagesDir", ".lake/packages") == manifest["packagesDir"] == ".lake/packages"
            and manifest["lakeDir"] == ".lake",
            "expected standard Lake directories")
    require(locked.keys() == approved.keys(),
            f"review missing or stale for {sorted(locked.keys() ^ approved.keys())}")
    require(direct.keys() <= locked.keys(), f"unlocked requirements: {sorted(direct.keys() - locked.keys())}")
    require(not locked or direct, "lock contains packages without a root dependency")
    owners = {}
    for name, lock in locked.items():
        review = approved[name]
        require(set(review) == {"name", "repo", "rev", "hash", "license", "reason", "spec", "impl"},
                f"{name}: check review fields")
        require(all(isinstance(review[k], str) and review[k].strip() for k in ("license", "reason")),
                f"{name}: record license and rationale")
        repo = review["repo"]
        require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_-][A-Za-z0-9_.-]*", repo),
                f"{name}: expected GitHub owner/repository")
        url = "https://github.com/" + repo
        require(lock["type"] == "git" and lock["url"] in (url, url + ".git"),
                f"{name}: unreviewed source")
        require(lock.get("subDir") is None and lock["configFile"] in ("lakefile.lean", "lakefile.toml")
                and lock.get("manifestFile") in (None, "lake-manifest.json"),
                f"{name}: expected package at repository root")
        require(REV.fullmatch(review["rev"]) and review["rev"] == lock["rev"],
                f"{name}: pin and review the resolved commit")
        require(re.fullmatch(r"sha256-[A-Za-z0-9+/]{43}=", review["hash"]),
                f"{name}: expected unpacked Nix SHA-256")
        require(lock["inherited"] is (name not in direct), f"{name}: direct dependency mismatch")
        if name in direct:
            dep = direct[name]
            require(set(dep) == {"name", "git", "rev"} and dep["git"] == lock["url"]
                    and dep["rev"] == lock["inputRev"] == lock["rev"],
                    f"{name}: use explicit git and the reviewed full commit in lakefile.toml")
        for layer in ("spec", "impl"):
            modules = review[layer]
            require(isinstance(modules, list) and len(modules) == len(set(modules)),
                    f"{name}: expected distinct {layer} imports")
            require(not modules or name in direct, f"{name}: declare a direct dependency before importing")
            for module in modules:
                require(MODULE.fullmatch(module) and module.split(".")[0] not in ("Init", "Std", "Lean"),
                        f"{name}: invalid external module {module}")
                require(owners.setdefault(module, name) == name, f"{module}: conflicting package owners")


def check(root):
    require(not (root / "lakefile.lean").exists(), "review alternate Lake configuration")
    require(not (root / ".lake/package-overrides.json").exists(),
            "local Lake overrides replace reviewed sources, check in a clean checkout")
    with (root / "lakefile.toml").open("rb") as handle:
        config = tomllib.load(handle)
    reviews = read(root / "policy/lean.json")
    validate(config, read(root / "lake-manifest.json"), reviews)
    print(f"Reviewed Lake packages: {len(reviews)} ({len(config.get('require', []))} direct)")


if __name__ == "__main__":
    try:
        check(ROOT)
    except (ValueError, KeyError, TypeError, OSError) as error:
        sys.exit(f"Dependency policy: {error}")
