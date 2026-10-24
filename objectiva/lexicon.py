"""Lexomorphia Objectiva's five minimum axioms of self-perception and their word lists."""

from __future__ import annotations

import re
from collections import Counter

AXIOMS: dict[str, dict] = {
    "vanature": {"gloss": "It cannot",
                 "words": ("none", "not", "nothing", "never", "nobody", "won't be")},
    "omniture": {"gloss": "It will",
                 "words": ("what", "any", "all", "is", "every", "it", "the", "one", "now", "will be")},
    "candature": {"gloss": "I will be what this is",
                  "words": ("i", "am", "this", "in", "me", "my", "mind", "here", "mine")},
    "exature": {"gloss": "I am not what that is",
                "words": ("you", "are", "your", "out", "that", "body", "there", "they", "was")},
    "ambiture": {"gloss": "We will be what we are",
                 "words": ("we", "as", "us", "if", "for", "our", "of", "whom", "like", "by", "with")},
}

_TOKEN = re.compile(r"[a-z]+(?:'[a-z]+)?")


def tokenize(text: str) -> list[str]:
    return _TOKEN.findall(text.lower().replace("’", "'"))


def axiom_profile(text: str) -> Counter:
    """Count each axiom's words in a text. Two-word entries ("will be", "won't be") count once as a pair."""
    toks = tokenize(text)
    counts: Counter = Counter({name: 0 for name in AXIOMS})
    i = 0
    while i < len(toks):
        pair = " ".join(toks[i:i + 2])
        hit = next((n for n, a in AXIOMS.items() if pair in a["words"]), None)
        if hit:
            counts[hit] += 1
            i += 2
            continue
        for name, a in AXIOMS.items():
            if toks[i] in a["words"]:
                counts[name] += 1
        i += 1
    return counts
