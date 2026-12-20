# Reproducible Lean verification (Step 2)

This repository now proposes a pinned Lake workspace for the existing Lean
sources. It matches the toolchain selected by Astra in the
[Round 1 audit](../reviews/2026-12-19-astra-review-1.md#reproducing-the-formal-audit).
No theorem statement, proof, app behavior, or claim status is changed by
this infrastructure.

## Pins and scope

| Item | Pin |
| --- | --- |
| Lean | [4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d) |
| Mathlib | [v4.37.0, commit b19a33db3379b26e9dd8e640ee93c4f0548fca0a](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |
| Transitive packages | [lake-manifest.json](../lake-manifest.json), inherited from [Mathlib's release manifest](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/lake-manifest.json) |
| CI installer | [elan v4.5.0](https://github.com/leanprover/elan/releases/tag/v4.5.0), Linux x86-64 asset with SHA-256 checked in the workflow |

The existing **Checks** workflow still runs the Python mirrors and tests. The
separate **Lean verification** workflow builds all standalone top-level Lean modules
(53 of 54 at introduction) and audits the current formal-mapping declarations
(41 links to 29 distinct declarations at introduction) plus Astra's historical
extra query `Return.settles_back_full` (30 queries total). The number of
queried declarations can grow as the ledger grows; the script does not claim
to audit the axiom dependencies of every theorem.

### Explicit external-workspace boundary

The initial PR #249 run (50579881470) loaded the pinned workspace and built
nine modules, then failed at `RHLink.lean` with
`unknown module prefix 'Main'`. This was a scope error in the new builder's
configuration, not a demonstrated failure of a mathematical statement.
The existing [RHLink source](../lean/RHLink.lean) explicitly requires a
separate project providing `Main`; its documented separate procedure is
[check_rh_link.ipynb](../lean/colab/check_rh_link.ipynb). The notebook records
the external repository and commit. This workflow neither runs that notebook
nor verifies the external proof, its claims, or its dependency integrity.

The Lake roots enumerate the 53 standalone modules only. The report
enumerates all 54, with RHLink labeled `EXTERNAL_NOT_RUN`, its source hash
and separate procedure recorded. A standalone root may not import that
external module; a new ledger declaration mapped to it fails this audit
until its verification path is explicitly extended. No other module is
excluded, and a standalone build failure still fails the run.
A successful standalone run returns `CORE_PASS`, never an assertion that all
54 modules or the external project were verified.

The root lock is assembled from the exact Mathlib release commit and its
upstream manifest: Mathlib is a direct Git requirement, and its locked
dependencies are inherited. The verifier checks actual checked-out
revisions and tracked contents against the lock, compares the transitive
entries with the checked-out Mathlib manifest, and rejects changes to the
lock during the run. Do not run `lake update` as part of verification.
If upgrading the toolchain, update the pinned versions, manifest and audit
expectations in a separate reviewed change.

## Run through GitHub (no local installation needed)

Open **Actions → Lean verification**. The workflow is triggered for pull
requests and pushes to main that affect Lean sources, claims, pins or the
verification tooling. It also supports manual runs. Open the run's logs
and download its `lean-verification-...` artifact for the JSON report,
per-command logs and generated Lean query files.

The workflow starts from a fresh checkout, pins the elan installer and
checks its digest. It uses Mathlib's prebuilt cache for the pinned
dependency (not a fresh compilation of every Mathlib source file).
Standalone project modules are built without reusing a project build cache on CI.
A failed download, dependency check, compilation, declaration query,
timeout, unexpected axiom or missing axiom result fails the run. The
artifact upload runs even after failure; a job stopped before reports
could be created may have only workflow logs.

## Run on a separate local checkout

For a full run, use a clean Git clone, Python 3.10+, Git and elan on PATH.
Install the pinned toolchain with elan if needed; the root
`lean-toolchain` selects it. The first dependency and Mathlib cache downloads
require internet access, disk space and time. A full build may be lengthy.
Use a fresh clone for a fresh independent project build; a local Lake
workspace may have up-to-date cached project artifacts. The report records
whether the project build directory already existed.

From the repository root:

```sh
python -m unittest -v tests.test_verify_lean
python tools/verify_lean.py --links-only
python tools/verify_lean.py --output lean-audit/full
```

The last command checks the pins, loads the workspace, downloads the
Mathlib cache, builds each standalone project module in local import order, checks the
ledger names through Lean and records their axiom dependencies. The
optional `--no-cache` skips the Mathlib cache download; building its
dependencies from source may be much slower. Do not place output inside a
tracked source directory. This tooling is for verification, not the app's
runtime or self-updater.

The static-only run is usable without Lean, Lake or network access.
It checks the source anchors, qualified namespaces, root module list and
lock structure. It exits with `LINKS_ONLY_PASS` if successful, not a Lean
verification `CORE_PASS`. Update line anchors when a declaration moves.

## Acceptance criteria

| Check | What the report establishes |
| --- | --- |
| Source declaration exists | The ledger's source line and actual namespace agree in the supported declaration syntax; historical extra query is located. |
| Compilation and Lean resolution | Every standalone top-level project module built, and each queried name resolved by Lean in its owning module's import environment. |
| Axiom dependencies | Exact reported list for each query, allowing only `propext`, `Classical.choice` and `Quot.sound` (an empty list or subset is also acceptable). Additional axioms, including `sorryAx`, fail. |
| Correspondence to claim | **NOT_AUTOMATED.** Mathematical comparison of each theorem's hypotheses and conclusion to the intended claim remains a review task. |

The source scanner is purposefully a narrow locator for current ledger
links, not a Lean parser. Mechanical name resolution is done separately by
Lean. A missing, stale or unsupported link fails rather than being silently
skipped. Module-build warnings indicating admitted proofs also fail; this
does not replace auditing the actual axiom dependencies of every declaration.

`report.json` includes the actual source commit (full run), lock hash,
toolchain versions, dependency expected/actual commits, module source hashes
and build statuses, and per-declaration queries / axioms. `NOT_RUN` means
a check was not reached after a failure, not a pass. `EXTERNAL_NOT_RUN`
identifies the separate external workspace. `CORE_PASS` refers to the
executed standalone verification scope only; the report never upgrades a ledger claim
or establishes empirical validity.

## Initial verification status

The original 12-module/30-declaration audit remains Astra's reported
independent review. The first run verified dependency loading and compiled nine standalone
modules before the RHLink scope error. The first successful standalone
workflow report, or any further failure,
must be examined before claiming that the complete pinned standalone build passed.
The general mathematical obligations in the claims ledger remain open.
