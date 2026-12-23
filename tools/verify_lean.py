"""Audit standalone Lean declarations and test references; never decide claim equivalence."""
from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import time
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MATHLIB_COMMIT = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
INVENTORY_PATH = "tools/lean-audit-inventory.json"
ENVIRONMENT_INVENTORY_PATH = "tools/lean-environment-theorems.json"
# The extra historical target from Astra's 30-declaration audit is not a
# current ledger link. Keep it explicitly, even if ledger links change.
HISTORICAL_EXTRA = {"Return.settles_back_full": "Return"}
# RHLink explicitly requires a separate upstream workspace (public import Main).
# This is a reviewed, named scope boundary, not a catch-all skip for build errors.
EXTERNAL_MODULES = {
    "RHLink": {
        "reason": "Requires Main from the external riemann-hypothesis workspace",
        "repository": "https://github.com/leanprover-community/riemann-hypothesis",
        "documented_commit": "553801f96851068878976251e8da08c783103a41",
        "separate_procedure": "lean/colab/check_rh_link.ipynb",
        # Hash of UTF-8 text with normalized newlines, portable across checkouts.
        "reviewed_procedure_sha256": "702333be5ab9fe4cd55c21cdfd6971aad3d2c50538a0168f74d48f83c73171c4",
        "embedded_sources": ["Bridge", "RHLink"],
    }
}


class VerificationError(RuntimeError):
    """A failed or incomplete check; never a successful audit."""


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# A Lean character is one scalar or a supported escape, followed by a
# closing apostrophe. Identifier primes are not character-literal openers.
CHAR_LITERAL = re.compile(r"""'(?:[^\\\r\n]|\\(?:[\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'""")


def identifier_continuation(char: str) -> bool:
    return char in "_'!?" or unicodedata.category(char)[0] in "LMN"


def mask_comments_and_strings(source: str) -> str:
    """Mask Lean comments, strings and character literals; keep lines.

    This is a deliberately narrow source locator, not a Lean parser. Actual
    declaration resolution is performed separately by Lean.
    """
    out = list(source)
    i, depth = 0, 0
    quoted = False

    def blank(j: int) -> None:
        if source[j] != "\n":
            out[j] = " "

    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                blank(i)
                blank(i + 1)
                i += 2
                continue
            blank(i)
        elif quoted:
            blank(i)
            if source[i] == "\\" and i + 1 < len(source):
                blank(i + 1)
                i += 2
                continue
            if source[i] == '"':
                quoted = False
        elif pair == "/-":
            depth = 1
            blank(i)
            blank(i + 1)
            i += 2
            continue
        elif pair == "--":
            end = source.find("\n", i)
            if end == -1:
                end = len(source)
            for j in range(i, end):
                blank(j)
            i = end
            continue
        elif source[i] == "'" and (i == 0 or not identifier_continuation(source[i - 1])):
            literal = CHAR_LITERAL.match(source, i)
            if literal is None:
                raise VerificationError("Unsupported character literal at line "
                                        + str(source.count("\n", 0, i) + 1))
            for j in range(i, literal.end()):
                blank(j)
            i = literal.end()
            continue
        elif source[i] == '"':
            quoted = True
            blank(i)
        i += 1
    if depth or quoted:
        raise VerificationError("Unterminated comment or string in source locator")
    return "".join(out)


NAME = r"[A-Za-z_][A-Za-z0-9_'.]*"
DECL = re.compile(r"^(?:(private|public)\s+)?(?:theorem|lemma)\s+(" + NAME + r")(?=\s|[(:{\[]|$)")
# In this repository every explicit theorem/lemma keyword must occur in a
# recognized declaration. A conservative token check also catches new
# modifiers, line continuations, quoted/unicode names and nested forms.
THEOREM_TOKEN = re.compile(r"(?<![\w.'])\b(?:theorem|lemma)\b(?![\w.'])")
NAMESPACE = re.compile(r"^namespace\s+(" + NAME + r")\s*$")
SECTION = re.compile(r"^(?:noncomputable\s+)?section(?:\s+(" + NAME + r"))?\s*$")
END = re.compile(r"^end(?:\s+(" + NAME + r"))?\s*$")


def source_theorems(source: str) -> dict[int, dict]:
    """Locate current public/private theorem forms; preserve exact names."""
    stack: list[tuple[str, str]] = []
    result = {}
    for n, line in enumerate(mask_comments_and_strings(source).splitlines(), 1):
        # Local declaration syntax used by this repository is at column zero.
        s = line.rstrip()
        if m := NAMESPACE.fullmatch(s):
            stack.append(("namespace", m[1]))
        elif m := SECTION.fullmatch(s):
            stack.append(("section", m[1] or ""))
        elif m := END.fullmatch(s):
            if not stack:
                raise VerificationError(f"Unmatched end at line {n}")
            kind, name = stack.pop()
            if m[1] and m[1] not in (name, name.rsplit(".", 1)[-1]):
                raise VerificationError(f"Unmatched end {m[1]} at line {n}")
        elif m := DECL.match(s):
            if len(THEOREM_TOKEN.findall(s)) != 1:
                raise VerificationError(f"Unsupported theorem declaration syntax at line {n}")
            name = m[2]
            ns = ".".join(v for k, v in stack if k == "namespace")
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = f"{ns}.{name}" if ns else name
            result[n] = {"name": full, "source_name": name, "private": m[1] == "private"}
        elif THEOREM_TOKEN.search(s):
            raise VerificationError(f"Unsupported theorem declaration syntax at line {n}")
    if stack:
        raise VerificationError("Unclosed namespace/section in source locator")
    return result


def source_declarations(source: str) -> dict[int, str]:
    """Public declarations suitable for explicit Lean source links."""
    return {n: row["name"] if "." in row["name"] else "_root_." + row["name"]
            for n, row in source_theorems(source).items() if not row["private"]}


LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\n]+)\)")
FORMAL_LINK = re.compile(r"\.\./lean/([A-Za-z][A-Za-z0-9_]*)\.lean#L([1-9][0-9]*)")
# The formal-mapping declaration cells use only comma-separated exact
# references; pairs of escaped backslashes before a link remain literal.
REFERENCE_TOKEN = r"(?:\\\\)*\[`" + NAME + r"`\]\(\.\./lean/[A-Za-z][A-Za-z0-9_]*\.lean#L[1-9][0-9]*\)"
REFERENCE_LIST = re.compile(REFERENCE_TOKEN + r"(?:,\s*" + REFERENCE_TOKEN + r")*")


HTML_COMMENT = re.compile(r"<!--.*?(?:-->|\Z)", re.S)


def mask_markdown_blocks(content: str) -> str:
    """Mask HTML comments and fenced/indented code blocks, preserving offsets.

    Formal mappings use a conservative subset of Markdown (ordinary links,
    usually in table rows). We do not attempt full CommonMark/GFM rendering.
    """
    def blank(text: str) -> str:
        return re.sub(r"[^\n]", " ", text)

    # Mask comments before headings or fences can be interpreted. A malformed
    # unclosed comment masks through EOF and cannot preserve link coverage.
    raw_content = content
    content = HTML_COMMENT.sub(lambda m: blank(m[0]), content)
    # A top-level opener must be unindented in the supported subset.
    # A GFM closer may have up to three spaces, but never a quote/list
    # prefix, tab/four-space indentation, or non-whitespace trailing text.
    # Do not interpret comments as whitespace for fence delimiters.
    opening = re.compile(r"^(`{3,}|~{3,})([^\n]*)$")
    closing = re.compile(r"^ {0,3}(`{3,}|~{3,})[ \t]*$")
    fence_like = re.compile(
        r"^[ \t]*(?:(?:>[ \t]*|(?:[-+*]|\d+[.)])[ \t]+))*"
        r"(`{3,}|~{3,})")
    lines = []
    fence = None
    offset = 0
    for raw_line in raw_content.splitlines(keepends=True):
        line = content[offset:offset + len(raw_line)]
        offset += len(raw_line)
        raw = raw_line.removesuffix("\n")
        masked = line.removesuffix("\n")
        if fence:
            end = closing.fullmatch(raw)
            if (end and end[1][0] == fence[0] and len(end[1]) >= fence[1]):
                if raw != masked:
                    raise VerificationError("Unsupported comment/fence interaction")
                fence = None
            lines.append(blank(raw_line))
            continue

        # Outside a fence, reject ambiguous container/indented openers and
        # comment masking that could hide a real opener or manufacture one.
        # In-fence lines use the raw closing rule above, not this locator.
        if fence_like.match(raw) or fence_like.match(masked):
            if raw != masked:
                raise VerificationError("Unsupported comment/fence interaction")
            start = opening.fullmatch(raw)
            if start is None or (start[1][0] == "`" and "`" in start[2]):
                raise VerificationError("Unsupported fenced code block opening")
            fence = (start[1][0], len(start[1]))
            lines.append(blank(raw_line))
        elif line.startswith(("    ", "\t")):
            lines.append(blank(line))
        else:
            lines.append(line)
    return "".join(lines)


def is_escaped(text: str, offset: int) -> bool:
    before = text[:offset]
    return bool((len(before) - len(before.rstrip("\\"))) % 2)


def markdown_code_spans(text: str) -> list[tuple[int, int]]:
    """Find matching unescaped opening backtick runs of equal length.

    A code span can be the *label* of a real declaration link. Only rejecting
    the opening bracket inside such a span preserves ordinary code labels.
    """
    runs = list(re.finditer(r"`+", text))
    spans = []
    i = 0
    while i < len(runs):
        opening = runs[i]
        # An escaped first backtick is literal; any remaining run may open.
        begin = opening.start() + int(is_escaped(text, opening.start()))
        size = opening.end() - begin
        if size:
            j = i + 1
            while j < len(runs):
                closing = runs[j]
                # Code spans do not cross paragraph boundaries.
                if re.search(r"\n[ \t]*\n", text[opening.end():closing.start()]):
                    break
                if len(closing[0]) == size:
                    spans.append((begin, closing.end()))
                    i = j
                    break
                j += 1
        i += 1
    return spans


def mapping_table_body_lines(section: str, claim: str) -> set[int]:
    """Accept only complete, rectangular pipe tables in the supported subset.

    GFM drops excess body cells. Require a real header/delimiter, exact width,
    explicit outer pipes and separate paragraph boundaries; reject escaped
    pipes instead of attempting general Markdown cell parsing.
    """
    lines = section.splitlines(keepends=True)
    body = set()
    offset, i = 0, 0
    while i < len(lines):
        line = lines[i]
        if not line.startswith("|"):
            offset += len(line)
            i += 1
            continue
        if i and lines[i - 1].strip():
            raise VerificationError(f"Unsupported table boundary in {claim}")
        header_width = None
        row = 0
        while i < len(lines) and lines[i].startswith("|"):
            line = lines[i].rstrip()
            if not line.endswith("|") or r"\|" in line:
                raise VerificationError(f"Unsupported table cell syntax in {claim}")
            cells = [cell.strip() for cell in line[1:-1].split("|")]
            if row == 0:
                header_width = len(cells)
            elif len(cells) != header_width:
                raise VerificationError(f"Table column count differs from header in {claim}")
            if row == 1 and not all(re.fullmatch(r":?-{3,}:?", cell) for cell in cells):
                raise VerificationError(f"Invalid table delimiter in {claim}")
            if row >= 2:
                body.add(offset)
            offset += len(lines[i])
            i += 1
            row += 1
        if row < 2 or (i < len(lines) and lines[i].strip()):
            raise VerificationError(f"Unsupported table boundary in {claim}")
    return body


def ledger_links(root: Path) -> tuple[list[dict], dict[str, str]]:
    """Check each formal-mapping source anchor and its actual qualified name."""
    claims = sorted((root / "claims").glob("CLAIM-*.md"))
    if not claims:
        raise VerificationError("No claim files found")
    parsed = {}
    rows = []
    targets: dict[str, str] = {}
    for claim in claims:
        raw_content = claim.read_text(encoding="utf-8")
        content = mask_markdown_blocks(raw_content)
        # An HTML block opened before a mapping could suppress its heading
        # and links too. Claim documents use no raw HTML outside comments.
        if re.search(r"</?[A-Za-z][A-Za-z0-9-]*(?=\s|/?>)[^>]*>", content):
            raise VerificationError(f"Unsupported raw HTML in claim: {claim.name}")
        match = re.search(r"^## Formal mapping\s*$\n(.*?)(?=^## |\Z)", content, re.M | re.S)
        if not match:
            raise VerificationError(f"Missing formal mapping: {claim.name}")
        # GFM splits table cells before interpreting inline HTML comments.
        # Masking a comment can therefore hide a delimiter or change a row
        # boundary. Use the original offsets, not just the masked row width.
        # The supported formal mapping (heading included) is comment-free;
        # comments elsewhere remain permitted and masked as before.
        for comment in HTML_COMMENT.finditer(raw_content):
            if comment.start() < match.end() and comment.end() > match.start():
                line = raw_content.count("\n", 0, comment.start()) + 1
                raise VerificationError(
                    f"HTML comment intersects formal mapping in {claim.name}:{line}")
        section = match[1]
        table_body = mapping_table_body_lines(section, claim.name)
        code_spans = markdown_code_spans(section)
        for link in LINK.finditer(section):
            label, url = link.groups()
            # Every code-labeled declaration or Lean-looking destination must
            # be a supported local source anchor. A misspelled directory
            # must not turn a declaration into an ignored ordinary link.
            if not (label.startswith("`") or ".lean" in url.lower()
                    or url.lower().startswith("../lean/")):
                continue
            if is_escaped(section, link.start()):
                raise VerificationError(f"Escaped Lean link in {claim.name}: {link[0]}")
            if any(begin <= link.start() < end for begin, end in code_spans):
                raise VerificationError(f"Lean link inside code span in {claim.name}: {link[0]}")
            if link.start() and section[link.start() - 1] == "!":
                raise VerificationError(f"Lean reference is an image in {claim.name}: {link[0]}")
            line_begin = section.rfind("\n", 0, link.start()) + 1
            line_end = section.find("\n", link.end())
            line = section[line_begin:line_end if line_end >= 0 else len(section)]
            # The supported mapping carries a link in an ordinary table
            # row or an unindented plain line, not a quote/list/container.
            if re.match(r"^[ \t]*(?:>|[-+*]\s|\d+[.)]\s)", line):
                raise VerificationError(f"Unsupported link container in {claim.name}: {link[0]}")
            dest = FORMAL_LINK.fullmatch(url)
            name = re.fullmatch(r"`(" + NAME + r")`", label)
            if not dest or not name:
                raise VerificationError(f"Unsupported Lean link in {claim.name}: {link[0]}")
            # Accept only a dedicated declaration-reference table cell or
            # standalone reference list. A nested link/destination or other
            # non-navigable construct cannot masquerade as a valid cell.
            column = link.start() - line_begin
            if line.startswith("|"):
                if line_begin not in table_body:
                    raise VerificationError(f"Lean link outside table body in {claim.name}")
                left = line.rfind("|", 0, column) + 1
                right = line.find("|", column)
                cell = line[left:right if right >= 0 else len(line)].strip()
            else:
                cell = line.strip()
            if not REFERENCE_LIST.fullmatch(cell):
                raise VerificationError(f"Unsupported declaration reference cell in {claim.name}: {cell}")
            module, line = dest[1], int(dest[2])
            if module not in parsed:
                file = root / "lean" / (module + ".lean")
                if not file.is_file():
                    raise VerificationError(f"Missing source module {module}")
                parsed[module] = source_declarations(file.read_text(encoding="utf-8"))
            expected = parsed[module].get(line)
            if name[1] != expected:
                raise VerificationError(
                    f"{claim.name}: {module}:{line} links {name[1]}, found {expected!r}"
                )
            key = name[1].removeprefix("_root_.")
            if key in targets and targets[key] != module:
                raise VerificationError(f"Conflicting source modules for {key}")
            targets[key] = module
            rows.append({"claim": claim.stem, "module": module, "line": line,
                         "declaration": name[1], "source_anchor": "PASS",
                         "claim_coverage": "NOT_AUTOMATED"})
    if not rows:
        raise VerificationError("No declaration links found in claim mappings")
    return rows, targets


def check_ledger_inventory(root: Path, rows: list[dict], targets: dict[str, str]) -> dict:
    """Require the reviewed inventory to match link identities and multiplicities.

    Line movement is allowed when anchors still resolve; deleting or replacing
    a reference requires a visible, independently reviewed inventory change.
    This is a versioned review guard, not cryptographic enforcement of approval.
    """
    path = root / INVENTORY_PATH
    inventory = json.loads(path.read_text(encoding="utf-8"))
    if (inventory.get("schema") != 1 or
            not re.fullmatch(r"[0-9a-f]{40}", inventory.get("baseline_revision", ""))):
        raise VerificationError("Missing or unsupported reviewed declaration inventory")
    claims = sorted(p.stem for p in (root / "claims").glob("CLAIM-*.md"))
    if claims != sorted(inventory["claim_files"]):
        raise VerificationError("Claim file inventory differs; review the inventory change")
    expected = Counter()
    for item in inventory["links"]:
        key = (item["claim"], item["module"], item["declaration"])
        count = item["count"]
        if (key in expected or not isinstance(count, int) or isinstance(count, bool)
                or count < 1 or key[0] not in claims):
            raise VerificationError(f"Invalid inventory entry: {item}")
        expected[key] = count
    actual = Counter((row["claim"], row["module"], row["declaration"].removeprefix("_root_."))
                     for row in rows)
    if actual != expected:
        raise VerificationError(
            f"Reviewed declaration inventory differs; missing={dict(expected - actual)}, "
            f"unreviewed={dict(actual - expected)}. Review inventory changes explicitly.")
    historical = inventory["historical_targets"]
    if historical != HISTORICAL_EXTRA:
        raise VerificationError("Reviewed historical target inventory differs")
    expected_targets = {name: module for _, module, name in expected}
    expected_targets.update(historical)
    if targets != expected_targets:
        raise VerificationError("Reviewed axiom target inventory differs")
    return {"status": "PASS", "path": INVENTORY_PATH, "sha256": sha256(path),
            "baseline_revision": inventory["baseline_revision"],
            "claim_files": len(claims), "link_occurrences": sum(expected.values()),
            "audit_targets": len(expected_targets)}


def add_historical_targets(root: Path, targets: dict[str, str]) -> None:
    for name, module in HISTORICAL_EXTRA.items():
        declarations = source_declarations(
            (root / "lean" / (module + ".lean")).read_text(encoding="utf-8"))
        if sum(v.removeprefix("_root_.") == name for v in declarations.values()) != 1:
            raise VerificationError(f"Historical audit declaration missing/ambiguous: {name}")
        if name in targets and targets[name] != module:
            raise VerificationError(f"Historical declaration source mismatch: {name}")
        targets[name] = module


def module_order(root: Path, external: frozenset[str] = frozenset()) -> list[str]:
    """Require every top-level source to be in exactly one declared scope."""
    modules = {p.stem: p for p in (root / "lean").glob("*.lean")}
    if not modules:
        raise VerificationError("No Lean sources")
    if not external <= modules.keys():
        raise VerificationError("Absent explicitly external module")
    modules = {name: path for name, path in modules.items() if name not in external}
    # Our Lake TOML deliberately uses a single JSON-compatible array for roots.
    # This avoids requiring tomllib for Python 3.10, supported by the app.
    config = (root / "lakefile.toml").read_text(encoding="utf-8")
    match = re.search(r"^roots\s*=\s*(\[.*\])\s*$", config, re.M)
    roots = json.loads(match[1]) if match else []
    if sorted(roots) != sorted(modules):
        raise VerificationError("Lake roots do not exactly enumerate standalone lean/*.lean")
    deps = {}
    for mod, path in modules.items():
        code = mask_comments_and_strings(path.read_text(encoding="utf-8"))
        # Lean allows horizontal indentation; keep newline handling after
        # import as well. Masked comments and strings cannot supply imports.
        imports = re.findall(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)",
                             code, re.M)
        imported = {item.removeprefix("«").removesuffix("»")
                    for line in imports for item in line.split()}
        if imported & external:
            raise VerificationError(f"Standalone module {mod} imports external module(s): "
                                    f"{sorted(imported & external)}")
        deps[mod] = imported & modules.keys()
    order = []
    while deps:
        ready = sorted(k for k, v in deps.items() if not v)
        if not ready:
            raise VerificationError("Cycle among local modules")
        order += ready
        deps = {k: v - set(ready) for k, v in deps.items() if k not in ready}
    return order


def validate_external_procedure(root: Path, metadata: dict, text: str) -> None:
    """Check the reviewed notebook still contains the pin and current source copies."""
    notebook = json.loads(text)
    code = []
    for cell in notebook["cells"]:
        if cell.get("cell_type") == "code":
            source = cell["source"]
            code.append("".join(source) if isinstance(source, list) else source)
    pin = "git checkout -q " + metadata["documented_commit"]
    if not any(pin in cell.splitlines() for cell in code):
        raise VerificationError("External notebook lacks documented checkout pin")
    for module in metadata["embedded_sources"]:
        header = f"%%writefile /content/rh/src/{module}.lean"
        copies = [cell.split("\n", 1)[1] for cell in code
                  if cell.startswith(header + "\n")]
        current = (root / "lean" / (module + ".lean")).read_text(encoding="utf-8")
        # Notebook cells omit the final newline of committed Lean files.
        if len(copies) != 1 or copies[0].rstrip("\n") != current.rstrip("\n"):
            raise VerificationError(f"External notebook source copy differs: {module}")


def external_module_report(root: Path) -> dict:
    """Document the existing separate verification path without asserting a pass."""
    result = {}
    for module, metadata in EXTERNAL_MODULES.items():
        path = root / "lean" / (module + ".lean")
        source = mask_comments_and_strings(path.read_text(encoding="utf-8"))
        if not re.search(r"^public import Main\s*$", source, re.M):
            raise VerificationError(f"External import changed; review scope for {module}")
        notebook = root / metadata["separate_procedure"]
        if not notebook.is_file():
            raise VerificationError(f"Missing separate verification procedure for {module}")
        notebook_text = notebook.read_text(encoding="utf-8")
        digest = hashlib.sha256(notebook_text.encode("utf-8")).hexdigest()
        if digest != metadata["reviewed_procedure_sha256"]:
            raise VerificationError(f"External procedure hash differs for {module}; review the change")
        validate_external_procedure(root, metadata, notebook_text)
        result[module] = {**metadata, "scope": "EXTERNAL", "status": "EXTERNAL_NOT_RUN",
                          "source_sha256": sha256(path), "procedure_sha256": digest,
                          "procedure_integrity": "PASS"}
    return result


def require_standalone_targets(targets: dict[str, str], modules: list[str]) -> None:
    outside = {name: module for name, module in targets.items() if module not in modules}
    if outside:
        raise VerificationError(f"Ledger declarations outside standalone audit scope: {outside}")


def locked_packages(root: Path) -> dict:
    if (root / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise VerificationError("Unexpected Lean toolchain pin")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("version") != "1.3.0" or manifest.get("packagesDir") != ".lake/packages":
        raise VerificationError("Unexpected Lake manifest schema or package path")
    entries = manifest["packages"]
    if not isinstance(entries, list) or not entries:
        raise VerificationError("Empty or malformed dependency lock")
    packages = {}
    for entry in entries:
        name = entry["name"]
        if (not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in packages
                or entry.get("type") != "git"
                or not re.fullmatch(r"[0-9a-f]{40}", entry.get("rev", ""))
                or entry.get("subDir") is not None
                or not entry.get("url", "").startswith("https://github.com/")):
            raise VerificationError(f"Unpinned, duplicate or unsupported dependency: {name}")
        packages[name] = entry
    mathlib = packages.get("mathlib", {})
    if (mathlib.get("rev") != MATHLIB_COMMIT or mathlib.get("url") != MATHLIB_URL
            or mathlib.get("inputRev") != MATHLIB_COMMIT or mathlib.get("inherited") is not False):
        raise VerificationError("Mathlib direct dependency pin mismatch")
    if any(e.get("inherited") is not True for n, e in packages.items() if n != "mathlib"):
        raise VerificationError("Expected all Mathlib transitive entries to be inherited")
    config = (root / "lakefile.toml").read_text(encoding="utf-8")
    if f'rev = "{MATHLIB_COMMIT}"' not in config or f'git = "{MATHLIB_URL}"' not in config:
        raise VerificationError("Lake configuration disagrees with Mathlib lock")
    return packages


def check_upstream_lock(root: Path, packages: dict) -> None:
    """Compare the inherited entries to Mathlib's checked-out release manifest."""
    upstream = json.loads(
        (root / ".lake/packages/mathlib/lake-manifest.json").read_text(encoding="utf-8"))
    expected = {e["name"]: {**e, "inherited": True} for e in upstream["packages"]}
    actual = {n: e for n, e in packages.items() if n != "mathlib"}
    if actual != expected:
        raise VerificationError("Transitive lock differs from pinned Mathlib manifest")


AXIOM_RESULT = re.compile(
    r"'([A-Za-z_][A-Za-z0-9_'.]*)' (?:depends on axioms:\s*\[([^\]]*)\]"
    r"|(does not depend on any axioms))"
)


def parse_axioms(output: str, expected: set[str]) -> dict[str, list[str]]:
    """Fail closed on missing, unexpected, duplicate or unrecognized results."""
    found = {}
    for match in AXIOM_RESULT.finditer(output):
        name = match[1].removeprefix("_root_.")
        if name in found:
            raise VerificationError(f"Duplicate axiom result for {name}")
        axioms = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
        found[name] = axioms
    if set(found) != expected:
        raise VerificationError(
            f"Axiom results mismatch; missing={sorted(expected - set(found))}, "
            f"unexpected={sorted(set(found) - expected)}"
        )
    return found


def check_axiom_policy(found: dict[str, list[str]]) -> None:
    for name, axioms in found.items():
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            raise VerificationError(f"{name}: unexpected axioms {sorted(unexpected)}")


ANNOTATION_SOURCE = "tests/test_lean.py"
AUDIT_PREFIX = "OBJECTIVA_CONST "
AUDIT_END = "OBJECTIVA_END "
CONSTANT_KINDS = {"theorem", "axiom", "definition", "opaque", "quotient",
                  "inductive", "constructor", "recursor"}


def annotation_inventory(root: Path, modules: list[str]) -> tuple[dict, dict]:
    """Cross-reference literal @proves decorators with actual source locations.

    This is the static stage; execution of module import and actual test
    discovery is checked separately. These are reference-coverage checks,
    not proof equivalence.
    """
    sources = {}
    public = {}
    for module in [*modules, *sorted(EXTERNAL_MODULES)]:
        for line, row in source_theorems(
                (root / "lean" / (module + ".lean")).read_text(encoding="utf-8")).items():
            key = (module, row["name"], row["private"])
            if key in sources:
                raise VerificationError(f"Ambiguous source theorem: {key}")
            entry = {**row, "module": module, "line": line,
                     "status": "EXTERNAL_NOT_RUN" if module in EXTERNAL_MODULES else "NOT_RUN"}
            sources[key] = entry
            if not row["private"]:
                tag = module + "." + row["source_name"]
                if tag in public:
                    raise VerificationError(f"Ambiguous theorem tag: {tag}")
                public[tag] = entry

    tree = ast.parse((root / ANNOTATION_SOURCE).read_text(encoding="utf-8"))
    annotations = {}
    accepted_decorators = set()
    class_counts = Counter(node.name for node in tree.body if isinstance(node, ast.ClassDef))
    for cls in tree.body:
        if not isinstance(cls, ast.ClassDef):
            continue
        if not any(ast.unparse(base) == "unittest.TestCase" for base in cls.bases):
            continue
        methods = Counter(node.name for node in cls.body if isinstance(node, ast.FunctionDef))
        for node in cls.body:
            if not isinstance(node, ast.FunctionDef):
                continue
            for decorator in node.decorator_list:
                if not (isinstance(decorator, ast.Call) and
                        isinstance(decorator.func, ast.Name) and decorator.func.id == "proves"):
                    continue
                if class_counts[cls.name] != 1:
                    raise VerificationError(f"Duplicate annotated test class: {cls.name}")
                if (not node.name.startswith("test_") or methods[node.name] != 1 or
                        not decorator.args or decorator.keywords):
                    raise VerificationError(f"Invalid @proves test at line {decorator.lineno}")
                accepted_decorators.add(id(decorator))
                for arg in decorator.args:
                    if not isinstance(arg, ast.Constant) or not isinstance(arg.value, str):
                        raise VerificationError(f"Nonliteral @proves at line {decorator.lineno}")
                    tag = arg.value
                    if tag in annotations or tag not in public:
                        raise VerificationError(f"Duplicate or unknown @proves reference: {tag}")
                    source = public[tag]
                    annotations[tag] = {"module": source["module"], "name": source["name"],
                                        "source_line": source["line"],
                                        "test": f"{cls.name}.{node.name}",
                                        "test_line": node.lineno, "annotation_line": decorator.lineno,
                                        "test_first_line": min(d.lineno for d in node.decorator_list),
                                        "discovery": "NOT_RUN",
                                        "status": source["status"],
                                        "claim_coverage": "NOT_AUTOMATED",
                                        "test_equivalence": "NOT_AUTOMATED"}
    # Reject misplaced/dynamic uses of the existing decorator API rather than
    # silently trusting the runtime dictionary (which overwrites duplicates).
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "proves":
            if id(node) not in accepted_decorators:
                raise VerificationError(f"Unsupported proves call at line {node.lineno}")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if any(isinstance(d, ast.Name) and d.id == "proves" for d in node.decorator_list):
                raise VerificationError(f"Missing reference in @proves at line {node.lineno}")
    if set(annotations) != set(public):
        raise VerificationError(f"Missing @proves references: {sorted(set(public) - set(annotations))}")
    return sources, annotations


DISCOVERY_SCRIPT = r"""
import importlib
import json
from pathlib import Path
import unittest

expected = Path("tests/test_lean.py").resolve()
module = importlib.import_module("tests.test_lean")
if Path(module.__file__).resolve() != expected:
    raise RuntimeError("Loaded test module is not the audited source")

def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test

def inspect_suite(loader, suite):
    if loader.errors:
        raise RuntimeError("; ".join(loader.errors))
    rows = {}
    for test in flatten(suite):
        cls = type(test)
        method = getattr(test, "_testMethodName", "")
        if cls.__module__ != module.__name__:
            continue
        name = cls.__name__ + "." + method
        fn = getattr(cls, method, None)
        code = getattr(fn, "__code__", None)
        if name in rows:
            raise RuntimeError("Duplicate discovered test: " + name)
        rows[name] = {
            "id": test.id(),
            "bound": getattr(module, cls.__name__, None) is cls,
            "source": Path(code.co_filename).resolve() == expected if code else False,
            "first_line": code.co_firstlineno if code else None,
            "skipped": bool(getattr(cls, "__unittest_skip__", False) or
                            getattr(fn, "__unittest_skip__", False)),
        }
    return rows

loader = unittest.TestLoader()
discovered = inspect_suite(loader, loader.discover("tests", pattern="test_lean.py", top_level_dir="."))
loader = unittest.TestLoader()
named = inspect_suite(loader, loader.loadTestsFromName("tests.test_lean"))
print("OBJECTIVA_DISCOVERY " + json.dumps({"discovered": discovered, "named": named,
                                          "proved": module.PROVED}))
"""


def check_annotation_discovery(root: Path, annotations: dict) -> dict:
    """Import the exact test module in a fresh process and inspect real suites.

    Match class binding, test identity, source file and decorated function
    line (not just names left in the runtime PROVED dictionary). Loading
    tests does not execute the test bodies; CI checks execution separately.
    """
    env = {k: val for k, val in os.environ.items() if not k.startswith("PYTHON")}
    try:
        result = subprocess.run([sys.executable, "-B", "-c", DISCOVERY_SCRIPT],
                                cwd=root, env=env, capture_output=True, text=True,
                                timeout=60, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError) as exc:
        raise VerificationError(f"Cannot discover annotated tests: {exc}; "
                                f"{getattr(exc, 'stderr', '')}") from exc
    outputs = [line.removeprefix("OBJECTIVA_DISCOVERY ") for line in result.stdout.splitlines()
               if line.startswith("OBJECTIVA_DISCOVERY ")]
    if len(outputs) != 1:
        raise VerificationError("Expected exactly one annotation discovery report")
    result = json.loads(outputs[0])
    if result["proved"] != {tag: row["test"].rsplit(".", 1)[1]
                            for tag, row in annotations.items()}:
        raise VerificationError("Runtime PROVED registry differs from static @proves inventory")
    tests = {row["test"]: row["test_first_line"] for row in annotations.values()}
    for label in ("discovered", "named"):
        suite = result[label]
        for test, first_line in tests.items():
            row = suite.get(test)
            if (not row or not row["bound"] or not row["source"] or row["skipped"] or
                    row["id"] != "tests.test_lean." + test or row["first_line"] != first_line):
                raise VerificationError(f"Annotated test missing, replaced or skipped in {label}: {test}")
    for row in annotations.values():
        row["discovery"] = "PASS"
    return {"status": "PASS", "annotated_test_methods": len(tests),
            "annotation_references": len(annotations),
            "discovered_test_methods": len(result["discovered"]),
            "named_test_methods": len(result["named"]),
            "test_execution": "NOT_RUN", "test_equivalence": "NOT_AUTOMATED"}


def environment_query(module: str) -> str:
    """Ask Lean itself for constants owned by exactly this imported module.

    Includes private and generated constants present in the imported kernel
    environment. Lean's own transitive axiom collector handles dependencies.
    The explicit source-theorem reconciliation prevents a missing private
    theorem or partial enumeration from silently passing.
    """
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module):
        raise VerificationError(f"Unsupported module name: {module}")
    return f"""import {module}
import Lean

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let owner : Name := `{module}
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == owner then
        let kind : String := match info with
          | .thmInfo _ => "theorem"
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
        let axioms ← Lean.collectAxioms name
        let payload := Json.mkObj [
          ("name", Json.str name.toString),
          ("user_name", Json.str (privateToUserName name).toString),
          ("kind", Json.str kind),
          ("axioms", Json.arr (axioms.map fun ax => Json.str ax.toString))]
        IO.println ("{AUDIT_PREFIX}" ++ payload.compress)
        count := count + 1
  IO.println ("{AUDIT_END}" ++ toString count)
"""


def parse_environment_audit(output: str, module: str) -> dict[str, dict]:
    """Read structured Lean results and fail on duplicate, partial or invalid output."""
    records = {}
    ends = []
    for line in output.splitlines():
        if line.startswith(AUDIT_PREFIX):
            if ends:
                raise VerificationError(f"{module}: constant result after audit trailer")
            try:
                row = json.loads(line[len(AUDIT_PREFIX):])
            except ValueError as exc:
                raise VerificationError(f"{module}: malformed constant result") from exc
            if (not isinstance(row, dict) or set(row) != {"name", "user_name", "kind", "axioms"}
                    or not all(isinstance(row[k], str) and row[k] for k in ("name", "user_name", "kind"))
                    or row["kind"] not in CONSTANT_KINDS
                    or not isinstance(row["axioms"], list)
                    or not all(isinstance(ax, str) and ax for ax in row["axioms"])
                    or len(row["axioms"]) != len(set(row["axioms"]))
                    or row["name"] in records):
                raise VerificationError(f"{module}: invalid or duplicate constant row: {row}")
            records[row["name"]] = {**row, "module": module, "status": "NOT_RUN"}
        elif line.startswith(AUDIT_END):
            ends.append(line[len(AUDIT_END):])
    if not records or ends != [str(len(records))]:
        raise VerificationError(f"{module}: missing or inconsistent audit trailer ({ends}, {len(records)} rows)")
    return records


def load_environment_inventory(root: Path, modules: list[str]) -> tuple[dict[str, set[str]], dict]:
    """Read exact candidate baseline exceptions. Changes require separate review."""
    path = root / ENVIRONMENT_INVENTORY_PATH
    inventory = json.loads(path.read_text(encoding="utf-8"))
    if (inventory.get("schema") != 1 or
            not re.fullmatch(r"[0-9a-f]{40}", inventory.get("baseline_revision", "")) or
            not re.fullmatch(r"[0-9a-f]{40}", inventory.get("tested_merge_revision", "")) or
            not re.fullmatch(r"[0-9a-f]{64}", inventory.get("artifact_sha256", "")) or
            not isinstance(inventory.get("modules"), dict) or
            set(inventory["modules"]) != set(modules)):
        raise VerificationError("Invalid environment-only theorem inventory metadata or module set")
    expected = {}
    for module, names in inventory["modules"].items():
        if (not isinstance(names, list) or
                not all(isinstance(name, str) and name and name == name.strip() for name in names)
                or names != sorted(set(names))):
            raise VerificationError(f"{module}: invalid environment-only theorem inventory")
        expected[module] = set(names)
    return expected, {"status": "NOT_RUN", "sha256": sha256(path),
                      "baseline_revision": inventory["baseline_revision"],
                      "tested_merge_revision": inventory["tested_merge_revision"],
                      "artifact_sha256": inventory["artifact_sha256"],
                      "expected_theorems": sum(map(len, expected.values()))}


def reconcile_environment(module: str, sources: dict, annotations: dict,
                          records: dict[str, dict],
                          environment_only_theorems: set[str] | frozenset[str] = frozenset()) -> None:
    """Require each source theorem and annotation to resolve in its owning module."""
    check_axiom_policy({name: row["axioms"] for name, row in records.items()})
    # A custom axiom declaration is impermissible even if collector output
    # for it were empty. Project-owned theorem dependencies are all audited.
    for name, row in records.items():
        if row["kind"] == "axiom" and name not in ALLOWED_AXIOMS:
            raise VerificationError(f"{module}: project-owned axiom {name}")
        if row["module"] != module:
            raise VerificationError(f"{module}: incorrect owner for {name}")
    actual = defaultdict(list)
    for name, row in records.items():
        if row["kind"] == "theorem":
            actual[(row["user_name"], name != row["user_name"])].append(name)
    resolved = {}
    for (owner, name, private), source in sources.items():
        if owner != module:
            continue
        matches = actual[(name, private)]
        if len(matches) != 1:
            raise VerificationError(f"{module}: source theorem {name} has {len(matches)} environment matches")
        resolved[(name, private)] = matches[0]
    authored = set(resolved.values())
    observed = {name for name, row in records.items()
                if row["kind"] == "theorem" and name not in authored}
    if observed != environment_only_theorems:
        raise VerificationError(
            f"{module}: environment-only theorem inventory differs; "
            f"unclassified={sorted(observed - environment_only_theorems)}, "
            f"missing={sorted(environment_only_theorems - observed)}")
    for tag, row in annotations.items():
        if row["module"] != module:
            continue
        if resolved.get((row["name"], False)) != row["name"]:
            raise VerificationError(f"{module}: @proves {tag} does not resolve to a public theorem")
        row["status"] = "PASS"
        row["lean_name"] = row["name"]
    for (owner, name, private), source in sources.items():
        if owner == module:
            source["lean_name"] = resolved[(name, private)]
            source["status"] = "PASS"
    for name, row in records.items():
        row["status"] = "PASS"
        row["source_correspondence"] = ("AUTHORED_THEOREM" if name in authored
                                        else "ENVIRONMENT_ONLY")


def compiled_correspondence_probe(directory: Path) -> None:
    """Compile isolated Lean declarations and exercise real audit output.

    Called by pinned Lean CI, not by the Python-only unit tests. The generated
    files live under lean-audit and never enter the authored project inventory.
    """
    directory = directory.resolve()
    lean_dir = directory / "lean"
    lean_dir.mkdir(parents=True, exist_ok=True)
    tests = directory / "tests"
    tests.mkdir(exist_ok=True)
    module = "CorrespondenceProbe"
    path = lean_dir / (module + ".lean")
    path.write_text("import Lean\ntheorem existing : True := trivial\n"
                    "public theorem extraAuditProbe : True := trivial\n"
                    "private theorem secret : True := trivial\n"
                    "def quote1 : Char := '\"'\n"
                    "public /- probe -/ theorem betweenQuotes : True := trivial\n"
                    "def quote2 : Char := '\"'\n", encoding="utf-8")
    (lean_dir / "RHLink.lean").write_text("-- external fixture, not compiled\n", encoding="utf-8")
    query = lean_dir / "AuditProbe.lean"
    query.write_text(environment_query(module), encoding="utf-8")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(lean_dir)
    env.pop("LEAN_SRC_PATH", None)

    def run(label, args):
        result = subprocess.run(args, cwd=lean_dir, env=env, capture_output=True,
                                text=True, timeout=120)
        (directory / (label + ".log")).write_text(result.stdout + result.stderr, encoding="utf-8")
        if result.returncode:
            raise VerificationError(f"Compiled correspondence probe failed: {label}\n"
                                    + result.stdout + result.stderr)
        check_admitted_warnings(result.stdout + result.stderr, module)
        return result.stdout

    run("build", ["lean", "-o", module + ".olean", path.name])
    records = parse_environment_audit(run("audit", ["lean", query.name]), module)
    if any(records.get(name, {}).get("kind") != "theorem"
           for name in ("extraAuditProbe", "betweenQuotes")):
        raise VerificationError("Compiled correspondence probe did not enumerate the added theorem")

    def annotations_with(*names):
        (directory / ANNOTATION_SOURCE).write_text(
            "import unittest\nclass Probe(unittest.TestCase):\n"
            "    @proves(" + ", ".join(repr(module + "." + name) for name in names) + ")\n"
            "    def test_probe(self): pass\n", encoding="utf-8")

    annotations_with("existing")
    try:
        annotation_inventory(directory, [module])
    except VerificationError as exc:
        if "Missing @proves references" not in str(exc) or module + ".extraAuditProbe" not in str(exc):
            raise
        print("Compiled probe: rejected missing annotation for public extraAuditProbe", flush=True)
    else:
        raise VerificationError("Compiled public theorem escaped correspondence coverage")
    annotations_with("existing", "extraAuditProbe")
    try:
        annotation_inventory(directory, [module])
    except VerificationError as exc:
        if "Missing @proves references" not in str(exc) or module + ".betweenQuotes" not in str(exc):
            raise
        print("Compiled probe: rejected missing annotation for betweenQuotes", flush=True)
    else:
        raise VerificationError("Compiled theorem between character literals escaped coverage")
    # Positive control: add the explicit reference and reconcile actual
    # environment output, including the private theorem and kernel axiom policy.
    annotations_with("existing", "extraAuditProbe", "betweenQuotes")
    sources, annotations = annotation_inventory(directory, [module])
    # Simulate a source-locator omission against actual compiled records.
    omitted = {key: row for key, row in sources.items() if row["name"] != "betweenQuotes"}
    omitted_annotations = {tag: row for tag, row in annotations.items()
                           if row["name"] != "betweenQuotes"}
    try:
        reconcile_environment(module, omitted, omitted_annotations, records)
    except VerificationError as exc:
        if "environment-only theorem inventory differs" not in str(exc) or "betweenQuotes" not in str(exc):
            raise
        print("Compiled probe: rejected unclassified kernel theorem betweenQuotes", flush=True)
    else:
        raise VerificationError("Compiled unclassified theorem escaped the exception inventory")
    reconcile_environment(module, sources, annotations, records)
    if len(sources) != 4 or not all(row["status"] == "PASS" for row in sources.values()):
        raise VerificationError("Compiled probe positive control did not resolve all four theorems")
    print("Compiled probe: accepted annotated public and private theorem coverage", flush=True)


def check_lean_version(output: str) -> None:
    version = re.search(r"\bversion\s+4\.37\.0(?:[,\s]|$)", output)
    commit = re.search(r"\bcommit\s+([0-9a-f]{12,40})\b", output)
    if not version or not commit or not LEAN_COMMIT.startswith(commit[1]):
        raise VerificationError("Actual Lean version/commit differs from the release pin")


ADMITTED_WARNING = re.compile(r"declaration uses\s+[`'‘“\"]sorry[`'’”\"]")


def check_admitted_warnings(output: str, module: str) -> None:
    """Reject Lean's admitted-proof diagnostic, including 4.37 backticks."""
    if ADMITTED_WARNING.search(output):
        raise VerificationError(f"Admitted proof warning while building {module}")


class Runner:
    def __init__(self, root: Path, output: Path):
        self.root, self.output = root, output
        output.mkdir(parents=True, exist_ok=True)
        self.report = {"schema": 1, "status": "FAIL", "claim_coverage": "NOT_AUTOMATED",
                       "platform": platform.platform(), "python": sys.version,
                       "expected_lean_commit": LEAN_COMMIT, "expected_mathlib_commit": MATHLIB_COMMIT,
                       "allowed_axioms": sorted(ALLOWED_AXIOMS), "commands": [], "modules": {},
                       "declarations": {}, "dependencies": {}, "errors": []}
        self.env = os.environ.copy()
        # Avoid inheriting an unrelated local proof workspace.
        self.env.pop("LEAN_PATH", None)
        self.env.pop("LEAN_SRC_PATH", None)
        self.env["LEAN_NUM_THREADS"] = "2"

    def save(self) -> None:
        (self.output / "report.json").write_text(
            json.dumps(self.report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def run(self, label: str, args: list[str], timeout: int = 1800) -> str:
        log = self.output / (label + ".log")
        entry = {"label": label, "argv": args, "log": log.name, "status": "FAIL"}
        self.report["commands"].append(entry)
        print(f"[lean audit] {label}: {' '.join(args)}", flush=True)
        start = time.monotonic()
        try:
            p = subprocess.run(args, cwd=self.root, env=self.env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                               errors="replace", timeout=timeout)
            log.write_text(p.stdout, encoding="utf-8")
            entry["returncode"] = p.returncode
            if p.returncode:
                # Keep the complete artifact, plus the diagnostic tail in the CI log.
                print(p.stdout[-6000:], file=sys.stderr, flush=True)
                raise VerificationError(f"{label} failed; see {log.name}")
            entry["status"] = "PASS"
            return p.stdout
        except subprocess.TimeoutExpired as exc:
            output = exc.stdout or b""
            if isinstance(output, bytes):
                output = output.decode("utf-8", errors="replace")
            log.write_text(output + "\nTIMEOUT\n", encoding="utf-8")
            raise VerificationError(f"{label} timed out; see {log.name}") from exc
        except OSError as exc:
            log.write_text(str(exc), encoding="utf-8")
            raise VerificationError(f"Could not execute {label}: {exc}") from exc
        finally:
            entry["seconds"] = round(time.monotonic() - start, 3)
            self.save()

    def dependencies(self, packages: dict, suffix: str) -> None:
        for name, entry in sorted(packages.items()):
            path = self.root / ".lake/packages" / name
            relative = str(path.relative_to(self.root))
            actual = self.run(f"dep-{name}-head-{suffix}",
                              ["git", "-C", relative, "rev-parse", "HEAD"]).strip()
            dirty = self.run(f"dep-{name}-status-{suffix}",
                             ["git", "-C", relative, "status", "--porcelain",
                              "--untracked-files=no"]).strip()
            self.report["dependencies"][name] = {
                "expected": entry["rev"], "actual": actual, "tracked_changes": bool(dirty),
                "status": "PASS" if actual == entry["rev"] and not dirty else "FAIL"}
            if actual != entry["rev"] or dirty:
                raise VerificationError(f"Dependency revision or tracked contents differ: {name}")
        check_upstream_lock(self.root, packages)

    def verify(self, links_only: bool, no_cache: bool) -> None:
        try:
            links, targets = ledger_links(self.root)
            modules = module_order(self.root, frozenset(EXTERNAL_MODULES))
            external = external_module_report(self.root)
            packages = locked_packages(self.root)
            add_historical_targets(self.root, targets)
            self.report["ledger_links"] = links
            self.report["ledger_inventory"] = check_ledger_inventory(self.root, links, targets)
            self.report["ledger_declarations"] = len({r["declaration"] for r in links})
            self.report["verification_scope"] = "STANDALONE_MATHLIB"
            self.report["modules"] = {m: {"status": "NOT_RUN", "scope": "STANDALONE",
                "source_sha256": sha256(self.root / "lean" / (m + ".lean"))} for m in modules}
            self.report["modules"].update(external)
            require_standalone_targets(targets, modules)
            self.report["declarations"] = {n: {"module": m, "status": "NOT_RUN",
                "axioms": None, "claim_coverage": "NOT_AUTOMATED"} for n, m in targets.items()}
            self.report["manifest_sha256"] = sha256(self.root / "lake-manifest.json")
            expected_environment, inventory_report = load_environment_inventory(self.root, modules)
            self.report["environment_only_theorem_inventory"] = inventory_report
            sources, annotations = annotation_inventory(self.root, modules)
            self.report["source_theorems"] = list(sources.values())
            self.report["annotation_resolution"] = annotations
            self.report["annotation_source_sha256"] = sha256(self.root / ANNOTATION_SOURCE)
            self.report["annotation_discovery"] = {"status": "FAIL"}
            self.report["annotation_discovery"] = check_annotation_discovery(self.root, annotations)
            print(f"Test discovery: {self.report['annotation_discovery']}", flush=True)
            self.report["environment_audit"] = {"status": "NOT_RUN", "modules": {},
                                                 "scope": "IMPORTED_STANDALONE_KERNEL_CONSTANTS"}
            self.report["source_checks"] = "PASS"
            if links_only:
                self.report["status"] = "LINKS_ONLY_PASS"
                return

            self.report["source_commit"] = self.run("source-commit", ["git", "rev-parse", "HEAD"]).strip()
            if self.run("source-status", ["git", "status", "--porcelain",
                                         "--untracked-files=normal"]).strip():
                raise VerificationError("Use a clean tracked checkout for a full verification")
            self.report["project_build_cache_present_at_start"] = (self.root / ".lake/build").exists()
            # Lake loads the pinned workspace and checks out dependencies from
            # its manifest. Never run lake update in the verification workflow.
            self.report["lake_version"] = self.run("lake-version", ["lake", "--version"]).strip()
            version = self.run("lean-version", ["lake", "env", "lean", "--version"])
            self.report["lean_version"] = version.strip()
            check_lean_version(version)
            self.dependencies(packages, "before")
            self.report["mathlib_cache"] = "NOT_REQUESTED" if no_cache else "REQUESTED"
            if not no_cache:
                self.run("mathlib-cache", ["lake", "exe", "cache", "get"])
                self.report["mathlib_cache"] = "COMMAND_PASSED"
            for mod in modules:
                result = self.report["modules"][mod]
                result["status"] = "FAIL"
                out = self.run(f"build-{mod}", ["lake", "build", f"+{mod}:olean"])
                check_admitted_warnings(out, mod)
                result["status"] = "PASS"
                self.save()

            grouped = defaultdict(list)
            for name, module in targets.items():
                grouped[module].append(name)
            for module, names in sorted(grouped.items()):
                names.sort()
                for name in names:
                    self.report["declarations"][name]["status"] = "FAIL"
                # One import at a time; never let another file accidentally
                # satisfy a declaration from the wrong namespace.
                audit = self.output / f"Audit_{module}.lean"
                audit.write_text("import " + module + "\n" + "".join(
                    f"#print axioms _root_.{name}\n" for name in names), encoding="utf-8")
                out = self.run(f"axioms-{module}", ["lake", "env", "lean", str(audit)])
                found = parse_axioms(out, set(names))
                for name, axioms in found.items():
                    self.report["declarations"][name]["axioms"] = axioms
                check_axiom_policy(found)
                for name in names:
                    self.report["declarations"][name]["status"] = "PASS"
                self.save()

            env_audit = self.report["environment_audit"]
            env_audit["status"] = "FAIL"
            for module in modules:
                audit = self.output / f"Environment_{module}.lean"
                audit.write_text(environment_query(module), encoding="utf-8")
                entry = {"status": "FAIL", "constants": {}}
                env_audit["modules"][module] = entry
                out = self.run(f"environment-{module}", ["lake", "env", "lean", str(audit)])
                records = parse_environment_audit(out, module)
                entry["constants"] = records
                reconcile_environment(module, sources, annotations, records, expected_environment[module])
                # Independently check ledger query results against environment
                # ownership and the same Lean transitive collector.
                for name in grouped.get(module, []):
                    if (name not in records or records[name]["kind"] != "theorem" or
                            set(records[name]["axioms"]) != set(self.report["declarations"][name]["axioms"])):
                        raise VerificationError(f"{module}: ledger/environment disagreement for {name}")
                entry["status"] = "PASS"
                entry["constant_count"] = len(records)
                entry["environment_only_theorems"] = sum(
                    r["kind"] == "theorem" and r["source_correspondence"] == "ENVIRONMENT_ONLY"
                    for r in records.values())
                self.save()
            if any(row["status"] not in {"PASS", "EXTERNAL_NOT_RUN"}
                   for row in [*sources.values(), *annotations.values()]):
                raise VerificationError("Incomplete source theorem or @proves resolution")
            inventory_report["status"] = "PASS"
            env_audit["status"] = "PASS"
            env_audit["constant_count"] = sum(e["constant_count"] for e in env_audit["modules"].values())
            self.report["source_theorem_counts"] = dict(Counter(r["status"] for r in sources.values()))
            self.report["annotation_counts"] = dict(Counter(r["status"] for r in annotations.values()))
            print(f"Environment constants: {env_audit['constant_count']}; "
                  f"source theorems: {self.report['source_theorem_counts']}; "
                  f"@proves: {self.report['annotation_counts']}", flush=True)

            self.dependencies(packages, "after")
            if sha256(self.root / "lake-manifest.json") != self.report["manifest_sha256"]:
                raise VerificationError("Lake rewrote the dependency lock")
            if self.run("source-status-after", ["git", "status", "--porcelain",
                                               "--untracked-files=normal"]).strip():
                raise VerificationError("Tracked source changed during verification")
            self.report["status"] = "CORE_PASS"
        except (VerificationError, OSError, ValueError, KeyError, SyntaxError) as exc:
            self.report["errors"].append(str(exc))
            print(f"Lean verification failed: {exc}", file=sys.stderr)
        finally:
            self.save()


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--links-only", action="store_true",
                        help="Source anchors, pins and Python test discovery; no Lean compilation or test bodies")
    parser.add_argument("--no-cache", action="store_true",
                        help="Skip the Mathlib cache download (potentially much slower)")
    parser.add_argument("--output", type=Path, default=Path("lean-audit"),
                        help="Directory for logs, generated queries and report.json")
    options = parser.parse_args(argv)
    runner = Runner(ROOT, options.output.resolve())
    runner.verify(options.links_only, options.no_cache)
    report = runner.report
    print(f"Result: {report['status']}; report: {runner.output / 'report.json'}")
    return 0 if report["status"] in {"CORE_PASS", "LINKS_ONLY_PASS"} else 1


if __name__ == "__main__":
    sys.exit(main())
