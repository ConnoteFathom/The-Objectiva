"""Reproduce the ledger declaration audit; never decide claim equivalence."""
from __future__ import annotations

import argparse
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

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MATHLIB_COMMIT = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
INVENTORY_PATH = "tools/lean-audit-inventory.json"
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


def mask_comments_and_strings(source: str) -> str:
    """Mask Lean's nested block comments, line comments and strings; keep lines.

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
        elif source[i] == '"':
            quoted = True
            blank(i)
        i += 1
    if depth or quoted:
        raise VerificationError("Unterminated comment or string in source locator")
    return "".join(out)


NAME = r"[A-Za-z_][A-Za-z0-9_'.]*"
DECL = re.compile(r"^(?:theorem|lemma)\s+(" + NAME + r")\b")
NAMESPACE = re.compile(r"^namespace\s+(" + NAME + r")\s*$")
SECTION = re.compile(r"^(?:noncomputable\s+)?section(?:\s+(" + NAME + r"))?\s*$")
END = re.compile(r"^end(?:\s+(" + NAME + r"))?\s*$")


def source_declarations(source: str) -> dict[int, str]:
    """Locate the supported top-level theorem/lemma forms, with namespaces."""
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
            name = m[1]
            ns = ".".join(v for k, v in stack if k == "namespace")
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = f"{ns}.{name}" if ns else name
            result[n] = full if "." in full else "_root_." + full
    if stack:
        raise VerificationError("Unclosed namespace/section in source locator")
    return result


LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\n]+)\)")
FORMAL_LINK = re.compile(r"\.\./lean/([A-Za-z][A-Za-z0-9_]*)\.lean#L([1-9][0-9]*)")


def ledger_links(root: Path) -> tuple[list[dict], dict[str, str]]:
    """Check each formal-mapping source anchor and its actual qualified name."""
    claims = sorted((root / "claims").glob("CLAIM-*.md"))
    if not claims:
        raise VerificationError("No claim files found")
    parsed = {}
    rows = []
    targets: dict[str, str] = {}
    for claim in claims:
        content = claim.read_text(encoding="utf-8")
        match = re.search(r"^## Formal mapping\s*$\n(.*?)(?=^## |\Z)", content, re.M | re.S)
        if not match:
            raise VerificationError(f"Missing formal mapping: {claim.name}")
        section = match[1]
        for link in LINK.finditer(section):
            label, url = link.groups()
            # Every code-labeled declaration or Lean-looking destination must
            # be a supported local source anchor. A misspelled directory
            # must not turn a declaration into an ignored ordinary link.
            if not (label.startswith("`") or ".lean" in url.lower()
                    or url.lower().startswith("../lean/")):
                continue
            dest = FORMAL_LINK.fullmatch(url)
            name = re.fullmatch(r"`(" + NAME + r")`", label)
            if not dest or not name:
                raise VerificationError(f"Unsupported Lean link in {claim.name}: {link[0]}")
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

            self.dependencies(packages, "after")
            if sha256(self.root / "lake-manifest.json") != self.report["manifest_sha256"]:
                raise VerificationError("Lake rewrote the dependency lock")
            if self.run("source-status-after", ["git", "status", "--porcelain",
                                               "--untracked-files=normal"]).strip():
                raise VerificationError("Tracked source changed during verification")
            self.report["status"] = "CORE_PASS"
        except (VerificationError, OSError, ValueError, KeyError) as exc:
            self.report["errors"].append(str(exc))
            print(f"Lean verification failed: {exc}", file=sys.stderr)
        finally:
            self.save()


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--links-only", action="store_true",
                        help="Static anchors and pins only; no Lean compilation")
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
