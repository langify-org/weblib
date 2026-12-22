#!/usr/bin/env python3
"""Verify mandatory bilingual (.ja.md) pairs and relative Markdown links and anchors."""
import re
import sys
import unicodedata
from collections import Counter
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[2]

SINGLE_LANGUAGE_FILES = {
    Path("AGENTS.md"),
    Path("THIRD_PARTY_NOTICES.md"),
    Path(".github/pull_request_template.md"),
}
SINGLE_LANGUAGE_DIRS = {
    Path("docs/progress"),
    Path(".github/ISSUE_TEMPLATE"),
}
IGNORED_PARTS = {".git", ".lake", "__pycache__"}

FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
INLINE_CODE_RE = re.compile(r"(`+)([^`]|(?!\1)`)*\1")
COMMENT_RE = re.compile(r"<!--.*?-->", re.DOTALL)
HEADING_RE = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")
HTML_ID_RE = re.compile(r"""\b(?:id|name)=["']([^"']+)["']""")
MD_LINK_RE = re.compile(r"!?\[(?:[^\[\]]|\[[^\[\]]*\])*\]\(\s*([^\s()]+)(?:\s+[\"'][^\"']*[\"'])?\s*\)")
REF_LINK_RE = re.compile(r"^ {0,3}\[[^\]]+\]:\s*(\S+)", re.MULTILINE)
HTML_ATTR_RE = re.compile(r"""\b(?:src|srcset|href)=["']([^"']+)["']""")
LINE_ANCHOR_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")


def markdown_files(root: Path) -> list[Path]:
    files = []
    for path in sorted(root.rglob("*.md")):
        rel = path.relative_to(root)
        if any(part in IGNORED_PARTS for part in rel.parts):
            continue
        files.append(rel)
    return files


def strip_code_and_comments(text: str) -> str:
    text = COMMENT_RE.sub("", text)
    out = []
    fence = None
    for line in text.splitlines():
        match = FENCE_RE.match(line)
        if match:
            marker = match.group(1)
            if fence is None:
                fence = (marker[0], len(marker))
                continue
            if marker[0] == fence[0] and len(marker) >= fence[1] and line.strip() == marker:
                fence = None
                continue
        if fence is None:
            out.append(INLINE_CODE_RE.sub("", line))
    return "\n".join(out)


def strip_markdown_inline(heading: str) -> str:
    heading = COMMENT_RE.sub("", heading)
    heading = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    heading = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", heading)
    heading = re.sub(r"`([^`]*)`", r"\1", heading)
    heading = re.sub(r"<[^>]+>", "", heading)
    heading = re.sub(r"[*_~]", "", heading)
    return heading.strip()


def gfm_slug(heading: str) -> str:
    plain = strip_markdown_inline(heading).lower()
    chars = []
    for ch in plain:
        if ch in (" ", "\t"):
            chars.append("-")
        elif ch in ("-", "_"):
            chars.append(ch)
        else:
            cat = unicodedata.category(ch)
            if cat.startswith(("L", "N", "M")):
                chars.append(ch)
    return "".join(chars)


def extract_anchors(text: str) -> set[str]:
    anchors = set(HTML_ID_RE.findall(COMMENT_RE.sub("", text)))
    counts: Counter[str] = Counter()
    fence = None
    for line in text.splitlines():
        match = FENCE_RE.match(line)
        if match:
            marker = match.group(1)
            if fence is None:
                fence = (marker[0], len(marker))
                continue
            if marker[0] == fence[0] and len(marker) >= fence[1] and line.strip() == marker:
                fence = None
                continue
        if fence is not None:
            continue
        heading = HEADING_RE.match(line)
        if heading:
            base = gfm_slug(heading.group(1))
            if not base:
                continue
            idx = counts[base]
            counts[base] += 1
            anchors.add(base if idx == 0 else f"{base}-{idx}")
    return anchors


def extract_targets(text: str) -> list[str]:
    cleaned = strip_code_and_comments(text)
    targets = list(MD_LINK_RE.findall(cleaned))
    targets.extend(REF_LINK_RE.findall(cleaned))
    for attr in HTML_ATTR_RE.findall(cleaned):
        for part in attr.split(","):
            token = part.strip().split()[0] if part.strip() else ""
            if token:
                targets.append(token)
    return targets


def is_single_language(rel: Path) -> bool:
    if rel in SINGLE_LANGUAGE_FILES:
        return True
    return any(rel.is_relative_to(directory) for directory in SINGLE_LANGUAGE_DIRS)


def check_bilingual_pairs(root: Path, files: list[Path]) -> list[str]:
    errors = []
    file_set = set(files)
    for rel in files:
        content = (root / rel).read_text(encoding="utf-8")
        if not content.strip():
            errors.append(f"{rel}: empty Markdown file")
        if rel.name.endswith(".ja.md"):
            canonical = rel.with_name(rel.name[:-6] + ".md")
            if is_single_language(canonical):
                errors.append(f"{rel}: unexpected .ja.md for single-language file {canonical}")
            elif canonical not in file_set:
                errors.append(f"{rel}: orphan Japanese translation without canonical {canonical}")
        else:
            if is_single_language(rel):
                continue
            ja = rel.with_name(rel.stem + ".ja.md")
            if ja not in file_set:
                errors.append(f"{rel}: missing mandatory Japanese translation {ja}")
    return errors


def check_links(root: Path, files: list[Path]) -> list[str]:
    errors = []
    anchor_cache: dict[Path, set[str]] = {}
    root_resolved = root.resolve()

    def anchors_for(md_path: Path) -> set[str]:
        if md_path not in anchor_cache:
            anchor_cache[md_path] = extract_anchors(md_path.read_text(encoding="utf-8"))
        return anchor_cache[md_path]

    for rel in files:
        source_path = root / rel
        text = source_path.read_text(encoding="utf-8")
        for raw in extract_targets(text):
            if raw.startswith(("http://", "https://", "mailto:")):
                continue
            if "://" in raw:
                errors.append(f"{rel}: unsupported URI scheme in link '{raw}'")
                continue
            path_part, sep, frag_part = raw.partition("#")
            fragment = unquote(frag_part) if sep else ""
            if not path_part:
                target = source_path
            else:
                target = (source_path.parent / unquote(path_part)).resolve()
                if not target.is_relative_to(root_resolved):
                    errors.append(f"{rel}: link '{raw}' escapes repository root")
                    continue
            if not target.exists():
                errors.append(f"{rel}: broken relative link '{raw}'")
                continue
            if not fragment:
                continue
            if target.is_dir():
                readme = target / "README.md"
                if readme.is_file() and fragment in anchors_for(readme):
                    continue
                errors.append(f"{rel}: fragment '#{fragment}' on directory link '{raw}'")
                continue
            if target.suffix == ".md":
                if fragment not in anchors_for(target):
                    errors.append(f"{rel}: missing heading/anchor '#{fragment}' in {target.relative_to(root_resolved)}")
            else:
                line_match = LINE_ANCHOR_RE.match(fragment)
                if not line_match:
                    errors.append(f"{rel}: unsupported fragment '#{fragment}' on non-Markdown file '{raw}'")
                    continue
                total_lines = len(target.read_text(encoding="utf-8").splitlines())
                start = int(line_match.group(1))
                end = int(line_match.group(2) or start)
                if not (1 <= start <= end <= total_lines):
                    errors.append(f"{rel}: out-of-range line anchor '#{fragment}' ({total_lines} lines) in '{raw}'")
    return errors


def check_repository(root: Path = ROOT) -> tuple[int, list[str]]:
    files = markdown_files(root)
    require_errors = [] if files else ["no Markdown files found"]
    errors = require_errors + check_bilingual_pairs(root, files) + check_links(root, files)
    return len(files), errors


def main() -> None:
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT
    count, errors = check_repository(root)
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        sys.exit(f"Documentation check failed with {len(errors)} error(s)")
    print(f"Checked {count} Markdown files: bilingual pairs and relative links OK")


if __name__ == "__main__":
    main()
