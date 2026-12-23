"""Render comparison regressions; actual cmark-gfm controls run in CI."""
from pathlib import Path
import os
import unittest

from tools import verify_rendered_claims as v

CLAIM = "CLAIM-001"
REF = "[`Return.c_pos`](../lean/Return.lean#L1375)"
LINK = '<a href="../lean/Return.lean#L1375"><code>Return.c_pos</code></a>'
HEADING = "<h2>Formal mapping</h2>"
REPORT = {"status": "LINKS_ONLY_PASS", "ledger_inventory": {"status": "PASS"},
          "ledger_links": [{"claim": CLAIM, "module": "Return", "line": 1375,
                            "declaration": "Return.c_pos"}]}
INVENTORY = {"claim_files": [CLAIM], "links": [{"claim": CLAIM, "module": "Return",
                                                  "declaration": "Return.c_pos", "count": 1}]}
MARKDOWN = ("## Formal mapping\n\n| Claim | Declaration | Scope | Evidence |\n"
            "| --- | --- | --- | --- |\n"
            "| Positivity | " + REF + " | scope | evidence |\n\n## Notes\n")


def check_html(html):
    return v.reconcile(v.rendered_links(html, CLAIM), REPORT, INVENTORY)


class RenderedHTMLChecks(unittest.TestCase):
    def test_exact_labels_destinations_and_scope(self):
        self.assertEqual(check_html(HEADING + "<table><tbody><tr><td>" +
                                    LINK + "</td></tr></tbody></table><h2>Notes</h2>" + LINK), 1)
        self.assertEqual(check_html(HEADING + "<p>" + LINK + "</p>"), 1)

    def test_missing_heading_or_duplicate_heading(self):
        for html in ("<pre><code>## Formal mapping</code></pre>" + LINK,
                     "<blockquote>" + HEADING + LINK + "</blockquote>",
                     HEADING + LINK + HEADING):
            with self.subTest(html=html), self.assertRaises(v.RenderError):
                check_html(html)

    def test_missing_replaced_or_extra_anchor(self):
        for html in (HEADING + "<code>" + REF + "</code>",
                     HEADING + '<img src="../lean/Return.lean#L1375" alt="Return.c_pos" />',
                     HEADING + LINK.replace("L1375", "L1376"),
                     HEADING + LINK.replace("Return.c_pos", "Return.c_pos2"),
                     HEADING + LINK.replace("<code>", "").replace("</code>", ""),
                     HEADING + LINK + LINK,
                     HEADING + "<h2>Notes</h2>" + LINK):
            with self.subTest(html=html), self.assertRaises(v.RenderError):
                check_html(html)

    def test_inventory_is_independently_required(self):
        rows = v.rendered_links(HEADING + LINK, CLAIM)
        with self.assertRaisesRegex(v.RenderError, "reviewed inventory differs"):
            v.reconcile(rows, REPORT, {"links": []})
        with self.assertRaisesRegex(v.RenderError, "successful current static"):
            v.reconcile(rows, {"status": "FAIL"}, INVENTORY)


@unittest.skipUnless(os.environ.get("CMARK_GFM"), "pinned renderer supplied by CI")
class ActualGFMChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary = Path(os.environ["CMARK_GFM"]).resolve()
        v.renderer_version(cls.binary)

    def check(self, markdown):
        return check_html(v.render_markdown(self.binary, markdown))

    def test_real_table_and_three_space_close(self):
        self.assertEqual(self.check(MARKDOWN), 1)
        for fence in ("~~~", "```"):
            self.assertEqual(self.check(fence + "\n   " + fence + "\n" + MARKDOWN), 1)

    def test_actual_overflow_comments_and_fences(self):
        for markdown in (
            MARKDOWN.replace("| Positivity |", "| x | y | z | w |"),
            MARKDOWN.replace("Positivity |", "Positivity <!-- x | y | z | --> |"),
            MARKDOWN.replace(REF, "`` " + REF + " ``"),
            MARKDOWN.replace(REF, "!" + REF),
            "~~~\n    ~~~\n" + MARKDOWN + "~~~\n",
            "~~~\n> ~~~\n" + MARKDOWN + "~~~\n",
            "```\n``` <!-- not a closer -->\n" + MARKDOWN + "```\n"):
            with self.subTest(markdown=markdown), self.assertRaises(v.RenderError):
                self.check(markdown)
