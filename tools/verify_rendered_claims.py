"""Independent, pinned cmark-gfm rendering check for claim declaration links.

This checks navigability in the renderer's HTML, not mathematical entailment
or the exact implementation/sanitization of the live GitHub website.
"""
from __future__ import annotations

import argparse
from collections import Counter
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CMARK_VERSION = "0.29.0.gfm.14"
CMARK_COMMIT = "7fe8904ee31fa24b772ae565c4908b1394850de6"
EXTENSIONS = ("table", "autolink", "strikethrough", "tagfilter", "tasklist")
DEST = re.compile(r"\.\./lean/([A-Za-z][A-Za-z0-9_]*)\.lean#L([1-9][0-9]*)")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
VOID = frozenset("area base br col embed hr img input link meta param source track wbr".split())


class RenderError(RuntimeError):
    pass


class MappingHTML(HTMLParser):
    """Read actual anchors under the unique top-level formal-mapping heading."""

    def __init__(self, claim: str):
        super().__init__(convert_charrefs=True)
        self.claim = claim
        self.stack: list[str] = []
        self.heading: list[str] | None = None
        self.mapping = False
        self.mapping_count = 0
        self.anchor: dict | None = None
        self.rows: list[tuple[str, str, int, str]] = []

    def handle_starttag(self, tag, attrs):
        if not self.stack and tag in {"h1", "h2"}:
            self.mapping = False
            self.heading = [] if tag == "h2" else None
        if tag == "a" and self.mapping:
            if self.anchor is not None:
                raise RenderError(f"{self.claim}: nested rendered anchors")
            hrefs = [value for name, value in attrs if name == "href"]
            if len(hrefs) != 1 or hrefs[0] is None:
                raise RenderError(f"{self.claim}: rendered anchor without a unique destination")
            self.anchor = {"href": hrefs[0], "text": [], "code": 0,
                           "other_markup": False}
        elif self.anchor is not None:
            if tag == "code":
                self.anchor["code"] += 1
            else:
                self.anchor["other_markup"] = True
        if tag not in VOID:
            self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_data(self, data):
        if self.heading is not None:
            self.heading.append(data)
        if self.anchor is not None:
            self.anchor["text"].append(data)

    def handle_endtag(self, tag):
        if tag in VOID:
            return
        if not self.stack or self.stack[-1] != tag:
            raise RenderError(f"{self.claim}: unbalanced renderer HTML near {tag}")
        if tag == "a" and self.anchor is not None:
            anchor, self.anchor = self.anchor, None
            label = "".join(anchor["text"])
            href = anchor["href"]
            if anchor["code"] or ".lean" in href.lower() or href.lower().startswith("../lean/"):
                dest = DEST.fullmatch(href)
                if (not dest or not NAME.fullmatch(label) or anchor["code"] != 1
                        or anchor["other_markup"]):
                    raise RenderError(f"{self.claim}: unsupported rendered declaration anchor {label!r} {href!r}")
                self.rows.append((self.claim, dest[1], int(dest[2]), label))
        if tag == "h2" and len(self.stack) == 1 and self.heading is not None:
            self.mapping = "".join(self.heading) == "Formal mapping"
            if self.mapping:
                self.mapping_count += 1
            self.heading = None
        self.stack.pop()

    def finish(self):
        self.close()
        if self.stack or self.anchor is not None:
            raise RenderError(f"{self.claim}: incomplete renderer HTML")
        if self.mapping_count != 1:
            raise RenderError(f"{self.claim}: expected one rendered top-level Formal mapping heading; "
                              f"found {self.mapping_count}")
        return self.rows


def rendered_links(html: str, claim: str):
    parser = MappingHTML(claim)
    parser.feed(html)
    return parser.finish()


def renderer_version(binary: Path) -> str:
    result = subprocess.run([str(binary), "--version"], capture_output=True, text=True,
                            check=True, timeout=30)
    version = result.stdout.strip()
    if not re.search(r"(?<![\w.])" + re.escape(CMARK_VERSION) + r"(?![\w.])", version):
        raise RenderError(f"Expected cmark-gfm {CMARK_VERSION}, got {version!r}")
    return version


def render_markdown(binary: Path, markdown: str) -> str:
    command = [str(binary), "--to", "html"]
    for extension in EXTENSIONS:
        command.extend(("--extension", extension))
    return subprocess.run(command, input=markdown, capture_output=True, text=True,
                          check=True, timeout=30).stdout


def reconcile(rendered, static_report, inventory):
    """Exact occurrence, destination and label comparison with two records."""
    if (static_report.get("status") not in {"LINKS_ONLY_PASS", "CORE_PASS"}
            or static_report.get("ledger_inventory", {}).get("status") != "PASS"):
        raise RenderError("A successful current static ledger report is required")
    actual = Counter(rendered)
    expected = Counter((row["claim"], row["module"], row["line"], row["declaration"])
                       for row in static_report["ledger_links"])
    if actual != expected:
        raise RenderError(f"Rendered/static declaration links differ: "
                          f"missing={dict(expected - actual)}, extra={dict(actual - expected)}")
    actual_inventory = Counter()
    for (claim, module, _, label), count in actual.items():
        actual_inventory[(claim, module, label.removeprefix("_root_."))] += count
    reviewed = Counter()
    for row in inventory["links"]:
        reviewed[(row["claim"], row["module"], row["declaration"])] += row["count"]
    if actual_inventory != reviewed:
        raise RenderError(f"Rendered/reviewed inventory differs: "
                          f"missing={dict(reviewed - actual_inventory)}, extra={dict(actual_inventory - reviewed)}")
    return sum(actual.values())


def verify(root: Path, binary: Path, static_report_path: Path) -> dict:
    version = renderer_version(binary)
    report = json.loads(static_report_path.read_text(encoding="utf-8"))
    inventory = json.loads((root / "tools/lean-audit-inventory.json").read_text(encoding="utf-8"))
    claims = sorted((root / "claims").glob("CLAIM-*.md"))
    if [p.stem for p in claims] != sorted(inventory["claim_files"]):
        raise RenderError("Claim file set differs from reviewed inventory")
    rows = []
    for claim in claims:
        html = render_markdown(binary, claim.read_text(encoding="utf-8"))
        rows.extend(rendered_links(html, claim.stem))
    count = reconcile(rows, report, inventory)
    return {"status": "RENDERED_LINKS_PASS", "renderer": version,
            "renderer_source_commit_expected": CMARK_COMMIT,
            "extensions": list(EXTENSIONS),
            "claim_mappings": len(claims), "link_occurrences": count,
            "claim_coverage": "NOT_AUTOMATED",
            "rendered_links": [{"claim": c, "module": m, "line": n, "declaration": d}
                               for c, m, n, d in rows]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--renderer", type=Path, required=True)
    parser.add_argument("--static-report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args()
    try:
        report = verify(ROOT, options.renderer.resolve(), options.static_report)
    except (RenderError, subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError) as exc:
        report = {"status": "FAIL", "error": str(exc), "claim_coverage": "NOT_AUTOMATED"}
    options.output.parent.mkdir(parents=True, exist_ok=True)
    options.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "rendered_links"}, indent=2))
    return 0 if report["status"] == "RENDERED_LINKS_PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
