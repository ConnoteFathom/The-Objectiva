# Reproducible Lean verification (Steps 2 and 4.5)

This repository has a pinned Lake workspace for the existing Lean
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
queried declarations can grow as the ledger grows, through explicitly reviewed
inventory changes. Step 4.5 extends this baseline: every standalone module
is also examined through Lean's imported kernel environment, checking
the axiom dependencies of its owned constants and resolving the public
source theorems named by the Python `@proves` annotations. The narrower
ledger queries remain separately reported for continuity.

### Reviewed declaration inventory (Step 2 correction)

[lean-audit-inventory.json](../tools/lean-audit-inventory.json) records the
six claim files, each claim/module/declaration identity and its occurrence
count (including repeats), and the historical extra query. The initial
inventory was taken from the independently checked CI artifact at
`214bbb4d3b470fefb205a952d1407eb8c4fd6db5` (run 50580502503),
not silently regenerated on each check.

Verification compares the current mapping and audit targets to this
inventory. Deleting a link, mistyping a path, or replacing one reference
with another cannot silently reduce audit coverage. Line-number movements
do not require an inventory edit if the updated anchors resolve to the same
declarations. Ordinary non-code links in the mapping remain allowed.

For legitimate additions, removals, or replacements, edit the inventory
explicitly in the same proposed PR and have the maintainers and reviewers
examine the inventory diff against the claim changes. Any reduction requires
an explicit justification and maintainer approval. There is no automatic
inventory regeneration command. This check detects drift from the **checked-in**
inventory; as with the rest of the verifier, a simultaneous deliberate edit
to the code or inventory is subject to human PR review, not an automated
proof of reviewer approval. The report records the inventory hash, baseline
revision and checked counts. Step 4.5 masks HTML comments and fenced/indented code blocks and rejects
escaped declaration links, links enclosed in inline code, image references,
raw HTML anywhere in a claim and unsupported quote/list containers.
Declaration links must appear in dedicated table body cells or standalone
comma-separated reference lists. Tables require a header, delimiter, exact
column count in every body row, explicit outer pipes and paragraph
boundaries; escaped cell pipes are not supported. This rejects overflow
rows whose extra cells GFM discards (Astra:S4.5-05). Because GFM can
interpret pipes inside HTML comments as table delimiters before interpreting
the comment, the entire formal-mapping section, including its heading, must
be comment-free (Astra:S4.5-06). The verifier checks comment intersections
against original source offsets before validating the masked table. Comments
outside the mapping are still allowed and masked. For fenced code blocks,
the supported subset requires column-zero openers, matching raw closing
fences at indentation zero to three spaces, no trailing non-whitespace,
and no ambiguous comment/fence or container-opening combinations
(Astra:S4.5-07). A four-space, tab-indented or quote-prefixed apparent
closer remains code content until a valid closer. Ordinary backtick code labels remain valid. These safeguards address Astra:S2-04,
S4.5-03 and Claude:R17-02 within the supported ledger Markdown convention.
This is a conservative syntax check, not a complete GitHub Markdown renderer:
human review still checks that the mapping is readable and correctly scoped.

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
external module, including indented import commands; a new ledger declaration mapped to it fails this audit
until its verification path is explicitly extended. No other module is
excluded, and a standalone build failure still fails the run.
A successful standalone run returns `CORE_PASS`, never an assertion that all
54 modules or the external project were verified. The verifier checks the
reviewed notebook's SHA-256 over UTF-8 text with normalized newlines, its
documented checkout pin, and both embedded source copies against the
committed Lean files (ignoring terminal newlines). An empty, altered or
out-of-date notebook fails the integrity check; it is never executed by this
workflow. A legitimate notebook update requires explicit review and a
reviewed hash update.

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
dependency (not a fresh compilation of every Mathlib source file). The
compilation and axiom audit trust the imported prebuilt Mathlib artifacts;
`CORE_PASS` is not an independent kernel replay of Mathlib.
For generated proofs such as `Shrink.lean` and `ShrinkWeak.lean`, the
committed Lean files are the artifacts of record for this build. The
workflow does not rerun the generators or claim their output is reproducible.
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
ledger names through Lean and records their axiom dependencies. Next it
imports each standalone module separately, enumerates its owned constants,
reconciles the public/private source theorem inventory and checks the axiom
policy and annotation resolution. The
optional `--no-cache` skips the Mathlib cache download; building its
dependencies from source may be much slower. Do not place output inside a
tracked source directory. This tooling is for verification, not the app's
runtime or self-updater.

The links-only run is usable without Lean, Lake or network access.
It checks the source anchors, qualified namespaces, root module list and
lock structure, reviewed declaration inventory and external procedure
integrity, and statically pairs literal `@proves` annotations with named
source theorems. It then imports the exact Python test module in a fresh
subprocess and checks actual unittest discovery and named-suite loading;
it does not execute the test bodies or resolve names in Lean.
It exits with `LINKS_ONLY_PASS` if successful, not a Lean
verification `CORE_PASS`. Update line anchors when a declaration moves.

## Acceptance criteria

| Check | What the report establishes |
| --- | --- |
| Source declaration exists | The ledger's source line and actual namespace agree in the supported declaration syntax; historical extra query is located. |
| Compilation and Lean resolution | Every standalone top-level project module built, and each queried name resolved by Lean in its owning module's import environment. |
| Axiom dependencies | Exact reported list for each ledger query and environment constant, allowing only `propext`, `Classical.choice` and `Quot.sound` (an empty list or subset is also acceptable). Additional axioms, including `sorryAx`, fail. |
| Python annotation resolution | Each literal `@proves` reference names an actual public theorem owned by the specified standalone module (or is explicitly external). |
| Test discoverability | Each annotated method is loaded in both unittest discovery and named-suite loading, with its original class binding, source and function line; duplicate annotated classes, replacements and skip markers fail. This checks availability, not the execution or mathematical meaning of the assertions. |
| Correspondence to claim | **NOT_AUTOMATED.** Mathematical comparison of each theorem's hypotheses and conclusion to the intended claim remains a review task. |

The source scanner is purposefully a narrow locator for current ledger
links (column-zero theorem/lemma forms, including explicit public/private),
not a general Lean parser. Every literal theorem/lemma keyword outside
masked comments, strings and character literals must be accounted for by the supported
declaration syntax; other forms fail closed rather than being omitted. Mechanical name resolution is done separately by
Lean. A missing, stale or unsupported link fails rather than being silently
skipped. Module-build warnings indicating admitted proofs also fail, including the
literal Lean 4.37 backtick form. The workflow additionally exercises the
warning detector on isolated temporary `sorry` and `admit` probe files
using the actual pinned Lean executable. No repository proof is edited.
The diagnostic guard still checks emitted warnings; the separate environment
audit additionally checks transitive axiom dependencies, including unused
project-owned axioms and private/generated helpers visible in that kernel
environment.

`report.json` includes the actual source commit (full run), lock hash,
toolchain versions, dependency expected/actual commits, module source hashes
and build statuses, and per-declaration queries / axioms. `NOT_RUN` means
a check was not reached after a failure, not a pass. `EXTERNAL_NOT_RUN`
identifies the separate external workspace. `CORE_PASS` refers to the
executed standalone verification scope only; the report never upgrades a ledger claim
or establishes empirical validity.

## Expanded audit (Step 4.5)

The reviewed base `43b460ec4e22897c51a28826da3ced761c475083` contains
1,100 explicitly named theorem/lemma declarations: 1,037 standalone public,
58 standalone private, and five external public. The 1,042 literal test
annotations match the public source names, including the five external
ones. The source scanner preserves terminal apostrophes and distinguishes
module filenames from actual namespaces and root declarations. The initial Step 4.5 submission at `55c5c7a3863b75e3f8544f8786743754f7f4d3a0`
also passed [Lean CI](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51038023025)
with 2,004 environment constants, 1,095 standalone authored theorems
and 1,037 standalone annotation resolutions, plus five explicitly external
references. [Python CI](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51038022881)
passed. Independent review identified the three failure-detection gaps
addressed by the amendment. Fresh CI is required for the amended revision.

The new generated `Environment_<module>.lean` queries use the pinned Lean
API: imported kernel constants, their originating module indices, and
`Lean.collectAxioms` (the transitive collector used by `#print axioms`).
They enumerate all constants owned by that module and present in the
imported kernel environment, including explicitly private theorems,
definitions, opaque constants and compiler-generated declarations. A
missing or ambiguous authored theorem, duplicate or incomplete result,
unexpected axiom, or disagreement with a ledger query makes the run fail.
The source locator recognizes plain and explicit public/private theorem and
lemma forms. It rejects unsupported literal declaration syntax, rather than
assuming that additional environment theorems are generated. The first
corrective revision adds a real pinned-Lean CI probe: compile a module
containing an extra public theorem, confirm the extra theorem in the kernel
audit, require rejection when its annotation is missing and then accept the
annotated positive control. Kernel constants outside the explicit source
inventory are labeled ENVIRONMENT_ONLY; these may be generated declarations,
and their axiom dependencies are audited without claiming a Python mirror.
The second corrective amendment recognizes character literals (including
escaped quotes) without treating identifier primes as string delimiters.
It tests the exact betweenQuotes reproduction with pinned Lean and requires
rejection of missing annotation and of a deliberately omitted source record.

The versioned `tools/lean-environment-theorems.json` lists the exact 503
previously environment-only theorem names by standalone module from the
digest-verified CORE_PASS artifact of run 51089472559 (artifact 17563646289;
head 649539c5fab6491e04a417e93599c3bae36ca417, tested merge 178ae7635d2e36871a8a7b1d1e34cf4159e65250).
Step 6.4 addendum proposes registering the new leaf module `Claim001` with
an empty exception list. The baseline artifact predates this module. None
of the 503 exception names is added, removed or reassigned; the new module
must pass fresh reconciliation. Step 6.5a similarly registers Claim002
with zero environment-only exceptions; the original 503 names remain
unchanged and the old artifact predates both roots.
The initial list is proposed for independent review, not a proof that every
entry is compiler-generated. Both new and missing environment-only theorem
names fail the full audit. Intentional changes, including generated names
that change with source/toolchain edits, require an explicit inventory diff
and review; there is no automatic expansion. Non-theorem constants remain
subject to the same axiom/ownership audit without requiring theorem tags.
This is a baseline-drift guard, not a general source parser or proof of
reviewer approval. An existing exception must not be used to hide authored
work. The character-literal and inventory checks address Astra:S4.5-04.
The audit does not claim to parse arbitrary macro-generated declarations or
enumerate non-kernel code, replay the Mathlib cache's compilation,
audit all Mathlib declarations, or run the external RHLink workspace.

Additional report fields:

- `source_theorems`: source line, actual qualified name, visibility,
  owning module and resolution status for each explicitly named theorem;
  private names also record the actual Lean-mangled name when resolved.
- `annotation_resolution`: source and test locations, owning module, exact
  Lean name, resolution status, and `test_equivalence: NOT_AUTOMATED`.
  Only literal, nonduplicate annotations on discoverable test methods
  within the existing `tests/test_lean.py` convention qualify.
- `annotation_discovery`: discovery result, counts of unique annotated
  methods and literal references, and both suite sizes. Each annotation
  records a separate discovery status. The subprocess compares the live
  registry and actual runnable method identities to the AST; it does not
  execute test bodies. The legacy Python coverage check also checks function
  identity against the loaded suite, independently of the CI verifier.
- `environment_only_theorem_inventory`: expected count, provenance, file hash and
  exact per-module reconciliation status. Static runs record NOT_RUN.
- `environment_audit`: status, per-module constants with kind, axiom
  list and source-correspondence classification, and total count. A trailer checks completeness of the serialized
  output; source reconciliation independently checks the named theorems.
- `source_theorem_counts` and `annotation_counts`: counts by status after a
  successful full audit. The five external tags remain `EXTERNAL_NOT_RUN`.

The stronger `CORE_PASS` is necessary for accepting this revision; static
success is not enough. Neither name resolution nor an axiom audit checks
whether a Python test mirrors all hypotheses of a theorem, or whether a
Lean statement entails the ledger's prose claim. Those remain independent
review obligations. No claim status is changed.

## Initial verification status

The original 12-module/30-declaration audit remains Astra's reported
independent review. The first run verified dependency loading and compiled nine standalone
modules before the RHLink scope error. The successful [standalone run 50580502503](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50580502503)
at merge revision `214bbb4d3b470fefb205a952d1407eb8c4fd6db5`
reported `CORE_PASS`: 53 standalone modules, 30 axiom queries, nine pinned
dependencies and no preexisting project build cache. The downloaded report
was checked against GitHub's artifact SHA-256. All 30 queried declarations
reported the three permitted axioms. No admitted-proof warnings appeared
in the 53 build logs. Subsequent reviews found failure-detection gaps
(Claude R4-01 and Astra S2-01–03); the corrective revision adds the
guards above without changing proofs or ledger claims. Its own CI results
must be examined separately.
The general mathematical obligations in the claims ledger remain open.
