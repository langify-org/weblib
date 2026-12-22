#!/usr/bin/env python3
"""Verify mandatory bilingual (.ja.md) pairs and relative Markdown links and anchors."""
import re
import sys
import unicodedata
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[2]

SINGLE_LANGUAGE_FILES = {
    Path("AGENTS.md"),
    Path("THIRD_PARTY_NOTICES.md"),
}
SINGLE_LANGUAGE_DIRS = {
    Path("docs/progress"),
    Path(".github"),
}
IGNORED_PARTS = {".git", ".lake", "__pycache__"}

FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
INLINE_CODE_RE = re.compile(r"(?<!`)(`+)(?!`)(.*?)(?<!`)\1(?!`)")
CODE_OR_COMMENT_RE = re.compile(INLINE_CODE_RE.pattern + r"|<!--")
HEADING_RE = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")
HTML_TAG_RE = re.compile(r"<[a-zA-Z][^>]*>")
HTML_ID_RE = re.compile(r"""\s(?:id|name)\s*=\s*["']([^"']+)["']""", re.I)
HTML_ATTR_RE = re.compile(r"""\s(src|srcset|href)\s*=\s*["']([^"']+)["']""", re.I)
MD_LABEL_RE = re.compile(r"!?\[((?:[^\[\]]|\[[^\[\]]*\])*)\]\(\s*")
MD_END_RE = re.compile(r"""(?:\s+(?:"[^"]*"|'[^']*'|\([^)]*\)))?\s*\)""")
REF_LINK_RE = re.compile(r"^ {0,3}\[[^\]]+\]:\s*(<[^>\n]+>|\S+)", re.MULTILINE)
LINE_ANCHOR_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")


def markdown_files(root: Path) -> list[Path]:
    files = []
    for path in sorted(root.rglob("*.md")):
        rel = path.relative_to(root)
        if any(part in IGNORED_PARTS for part in rel.parts):
            continue
        files.append(rel)
    return files


def visible_lines(text: str) -> Iterator[str]:
    """Skip fences and comments. Keep inline code for the text of headings."""
    fence = None
    in_comment = False
    for line in text.splitlines():
        if fence is not None:
            if fence.fullmatch(line):
                fence = None
            continue
        if not in_comment and (match := FENCE_RE.match(line)):
            marker = match.group(1)
            fence = re.compile(r"^ {0,3}" + marker + marker[0] + r"*\s*$")
            continue
        start = 0
        parts = []
        while True:
            if in_comment:
                end = line.find("-->", start)
                if end == -1:
                    break
                in_comment = False
                start = end + 3
            match = CODE_OR_COMMENT_RE.search(line, start)
            if not match:
                parts.append(line[start:])
                break
            in_comment = match[0] == "<!--"
            parts.append(line[start:match.start() if in_comment else match.end()])
            start = match.end()
        yield "".join(parts)


def inline_links(text: str) -> Iterator[tuple[int, int, str, str]]:
    """Yield source spans, labels and destinations, allowing balanced parentheses."""
    for label in MD_LABEL_RE.finditer(text):
        start = end = label.end()
        if text.startswith("<", start):
            close = text.find(">", start)
            if close == -1:
                continue
            end = close + 1
        else:
            depth = 0
            while end < len(text) and not text[end].isspace():
                if text[end] == "\\":
                    end += 2
                    continue
                if text[end] == "(":
                    depth += 1
                elif text[end] == ")":
                    if depth == 0:
                        break
                    depth -= 1
                end += 1
            if depth:
                continue
        if closing := MD_END_RE.match(text, end):
            yield label.start(), closing.end(), label[1], text[start:end]


def strip_markdown_inline(heading: str) -> str:
    for start, end, label, _ in reversed(list(inline_links(heading))):
        heading = heading[:start] + label + heading[end:]

    def plain(text: str) -> str:
        text = re.sub(r"<[^>]+>", "", text)
        return re.sub(r"(?<!\w)(_{1,2})(?=\S)(.+?)(?<=\S)\1(?!\w)", r"\2", text)

    # HTML and emphasis markers inside a code span are literal heading text.
    parts = []
    start = 0
    for code in INLINE_CODE_RE.finditer(heading):
        parts.extend([plain(heading[start:code.start()]), code[2]])
        start = code.end()
    parts.append(plain(heading[start:]))
    return "".join(parts).strip()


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
    anchors = set()
    counts: Counter[str] = Counter()
    for line in visible_lines(text):
        for tag in HTML_TAG_RE.findall(INLINE_CODE_RE.sub("", line)):
            anchors.update(HTML_ID_RE.findall(tag))
        heading = HEADING_RE.match(line)
        if heading:
            base = gfm_slug(heading.group(1))
            if not base:
                continue
            slug = base
            while slug in counts:
                counts[base] += 1
                slug = f"{base}-{counts[base]}"
            counts[slug] = 0
            anchors.add(slug)
    return anchors


def markdown_destination(raw: str) -> str:
    if raw.startswith("<") and raw.endswith(">"):
        raw = raw[1:-1]
    return re.sub(r"\\([()\\])", r"\1", raw)


def extract_targets(text: str) -> list[str]:
    cleaned = "\n".join(INLINE_CODE_RE.sub("", line) for line in visible_lines(text))
    targets = []
    for _, _, label, raw in inline_links(cleaned):
        if raw:
            targets.append(markdown_destination(raw))
        if "![" in label:
            targets.extend(markdown_destination(src) for _, _, _, src in inline_links(label) if src)
    targets.extend(markdown_destination(raw) for raw in REF_LINK_RE.findall(cleaned))
    for tag in HTML_TAG_RE.findall(cleaned):
        for name, value in HTML_ATTR_RE.findall(tag):
            if name.lower() == "srcset":
                targets.extend(part.split()[0] for part in value.split(",") if part.strip())
            else:
                targets.append(value)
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
            path_part = path_part.partition("?")[0]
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
