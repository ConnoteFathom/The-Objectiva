# Independent rendered declaration-link verification

This supplementary verification lane is proposed in response to the
repeated Markdown visibility regressions found during Step 4.5, especially
Astra:S4.5-03, S4.5-05, S4.5-06 and S4.5-07. It introduces a separate
read-only CI workflow; it neither replaces the Python source locator nor
modifies Lean, the claims, or the reviewed inventories.

## Dependency and scope

The workflow builds GitHub's open-source cmark-gfm 0.29.0.gfm.14,
commit `7fe8904ee31fa24b772ae565c4908b1394850de6`, in an isolated build
directory using CMake. Checkout, setup-python and upload-artifact actions
are also pinned. The workflow verifies the checkout commit and the tool's
version. The Python checker uses only the standard library. The renderer
enables table, autolink, strikethrough, tagfilter and tasklist extensions;
raw HTML is not enabled. This reproduces the selected GFM parser's link
structure, not necessarily the complete live GitHub page, sanitization,
or future rendering behavior. The pin is a reviewable dependency and
updates must be reviewed.

## Acceptance evidence

The existing source-side verifier writes its static report. Independently,
cmark-gfm renders each reviewed claim file to HTML. The supplementary
checker requires exactly one rendered top-level Formal mapping heading per
claim; collects actual navigable declaration anchors in that section;
compares exact rendered labels, paths, line anchors and occurrence counts
with the source report; and separately reconciles normalized declaration
identities and multiplicities to the checked-in reviewed inventory.
It ignores anchors outside that section and does not treat images or literal
code as navigable links. Missing, extra, or replaced references fail.

The current baseline is six formal mappings and 73 reviewed link
occurrences. The workflow writes a separate report with status
RENDERED_LINKS_PASS or FAIL and preserves the source-side report.
claim_coverage remains NOT_AUTOMATED. This is a render-side comparison,
not proof validity, mathematical claim correspondence, or empirical
validation. It is not a branch-protection or reviewer-approval mechanism;
maintainer approval remains necessary.

The actual-renderer regressions cover the concealed overflow comment,
overflow cells, enclosing code spans, images and the invalid four-space,
blockquote and comment-suffixed closing fences, alongside valid links
and ordinary three-space closing fences. Pure HTML comparison tests cover
wrong labels and anchors, duplicates and absent headings even without
the renderer installed.

## Running

Use the pinned cmark-gfm checkout and build as documented in
.github/workflows/rendered-claim-links.yml, then:

```sh
export CMARK_GFM=/absolute/path/to/cmark-gfm
python -m unittest -v tests.test_rendered_claims
python tools/verify_lean.py --links-only --output rendered-claim-audit/static
python tools/verify_rendered_claims.py --renderer "$CMARK_GFM" \
  --static-report rendered-claim-audit/static/report.json \
  --output rendered-claim-audit/report.json
```

Fresh CI must run the actual-renderer controls and the complete ledger
check; a local unit run without cmark-gfm skips those two integration
tests and is not rendered-link acceptance. The separate proposal requires
independent review and the maintainer's merge decision. No Step 5
authorization is inferred.
