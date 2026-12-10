"""Shadow hypothesis, test 1: do the five loci compress as one structure?

"Shadows of One Structure" (owner's doc, 2026-12-10) proposes: if the five Lexomorphia loci are
projections of one structure of meaning, text tagged by locus should compress better when modelled
as one structure than as five independent streams. This script turns that into two checks that can
fail, each against a fair baseline, decided by rules fixed before any result was seen.

Text is reduced to its locus words, in order, tagged by the engine's own reader
(objectiva.caption.loci; "will be" and "won't be" count as one word). Every cost is a real code
length in bits: each model predicts the next symbol from what it has already seen and pays
-log2(probability), the length an arithmetic coder would write (an adaptive, "prequential" code,
so no model is fitted on the text it is scored on).

Check A, one structure or five independent streams?
    five    the order the loci come in costs what its plain frequencies say (no memory), and each
            locus's words are coded from the previous word of the same locus only
    one     the order the loci come in is coded from the previous locus, and each word from the
            previous locus word of any locus
    gain    (five - one) / number of locus words, in bits per word
    baseline  the same texts with each locus stream turned round by its own random amount (a
            circular shift) and the locus order shuffled: every stream keeps its own internal order
            and size, but the streams no longer line up with each other, as if they were independent
    PASS    if the real gain is above every one of the shifted copies (200 by default, p < 0.005)
    note    ordinary grammar already ties "i" to "am" and "the" to "of", so this check is expected
            to pass for almost any grouping of these words; passing it shows the streams are not
            independent, not that the grouping is Lexomorphia's.

Check B, is it Lexomorphia's grouping, or would any grouping do?
    cost    a "one structure" code that knows only the directions: the locus sequence coded from
            the previous two loci, then each word coded from its locus alone. A grouping that
            captures real structure makes this code shorter.
    baseline  random regroupings (1,000 by default) of the same 45 words into five groups of the same sizes
    PASS    if Lexomorphia's grouping is shorter than at least 95% of random regroupings
    reference  a plain grammar grouping of the same words (pronoun-I, pronoun-you, pronoun-we,
            negation, function words), reported for comparison only. It is also the check's
            positive control: if even a plain grammar grouping cannot beat random ones, the text is
            too small for check B to say anything either way.

Usage:
    python experiments/shadow_compression.py FILE [FILE ...] [--out results.json]
Each file is one text (a .csv is read by its "line" column, speaker prefixes dropped).
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import random
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from objectiva.caption import loci  # noqa: E402
from objectiva.lexicon import AXIOMS  # noqa: E402

NAMES = list(AXIOMS)
LISTED = {part for a in AXIOMS.values() for entry in a["words"] for part in entry.split()}
SHIFTS = 200
REGROUPS = 1000
GRAMMAR = {  # reference only: a plain part-of-speech style grouping of the same 45 words
    "self": ("i", "am", "me", "my", "mine", "mind", "this", "here", "in"),
    "other": ("you", "are", "your", "they", "that", "there", "out", "body", "was"),
    "group": ("we", "us", "our", "whom", "as", "like", "if"),
    "negation": ("none", "not", "nothing", "never", "nobody", "won't be"),
    "function": ("what", "any", "all", "is", "every", "it", "the", "one", "now", "will be",
                 "for", "of", "by", "with"),
}


def words_of(text: str) -> list[str]:
    """The locus words of a text, in order, lower case; a two-word entry is one word."""
    out, prev = [], None
    for shown, axiom in loci(text):
        w = shown.lower().replace("’", "'")
        if axiom is None or w not in LISTED:
            prev = None  # not a locus word, or a sound-alike ("knot"), which is not on the word lists
            continue
        if prev is not None and f"{prev[0]} {w}" in AXIOMS[prev[1]]["words"]:
            out[-1] = f"{prev[0]} {w}"
            prev = None
            continue
        out.append(w)
        prev = (w, axiom)
    return out


def read_file(path: str) -> list[str]:
    if path.endswith(".csv"):
        with open(path, encoding="utf-8") as f:
            rows = list(csv.DictReader(f))
        text = "\n".join(r.get("line", "").split(":", 1)[-1] for r in rows)
    else:
        with open(path, encoding="utf-8", errors="replace") as f:
            text = f.read()
    return words_of(text)


class Adaptive:
    """Predicts the next symbol from counts seen so far, backing off to a lower order:
    p(x | ctx) = (n(ctx, x) + a * p_low(x)) / (n(ctx) + a), with the lowest order add-1/2 over
    a known alphabet. Returns code lengths in bits."""

    def __init__(self, alphabet, a: float = 1.0):
        self.alphabet = list(alphabet)
        self.a = a
        self.n0: Counter = Counter()
        self.t0 = 0
        self.n: dict = defaultdict(Counter)
        self.t: Counter = Counter()

    def p0(self, x):
        return (self.n0[x] + 0.5) / (self.t0 + 0.5 * len(self.alphabet))

    def p(self, x, ctx=None):
        if ctx is None:
            return self.p0(x)
        return (self.n[ctx][x] + self.a * self.p0(x)) / (self.t[ctx] + self.a)

    def code(self, x, ctx=None) -> float:
        bits = -math.log2(self.p(x, ctx))
        self.n0[x] += 1
        self.t0 += 1
        if ctx is not None:
            self.n[ctx][x] += 1
            self.t[ctx] += 1
        return bits


def tags(seq, group):
    return [group[w] for w in seq]


def cost_five(docs, group) -> float:
    """Five independent streams plus a memoryless interleaving."""
    vocab = defaultdict(set)
    for d in docs:
        for w in d:
            vocab[group[w]].add(w)
    tag_m = Adaptive(sorted(set(group.values())))
    word_m = {k: Adaptive(sorted(v)) for k, v in vocab.items()}
    bits = 0.0
    for d in docs:
        last = {}
        for w in d:
            k = group[w]
            bits += tag_m.code(k)
            bits += word_m[k].code(w, last.get(k))
            last[k] = w
    return bits


def cost_one(docs, group) -> float:
    """One stream: the locus order from the previous locus, each word from the previous word."""
    vocab = defaultdict(set)
    for d in docs:
        for w in d:
            vocab[group[w]].add(w)
    tag_m = Adaptive(sorted(set(group.values())))
    word_m = {k: Adaptive(sorted(v)) for k, v in vocab.items()}
    bits = 0.0
    for d in docs:
        pk = pw = None
        for w in d:
            k = group[w]
            bits += tag_m.code(k, pk)
            bits += word_m[k].code(w, pw)
            pk, pw = k, w
    return bits


def cost_directions(docs, group) -> float:
    """Check B's code: the locus sequence from the previous two loci, each word from its locus alone."""
    vocab = defaultdict(set)
    for d in docs:
        for w in d:
            vocab[group[w]].add(w)
    tag_m = Adaptive(sorted(set(group.values())))
    word_m = {k: Adaptive(sorted(v)) for k, v in vocab.items()}
    bits = 0.0
    for d in docs:
        h = (None, None)
        for w in d:
            k = group[w]
            bits += tag_m.code(k, h if h[0] is not None else None)
            bits += word_m[k].code(w)
            h = (h[1], k)
    return bits


def shifted(docs, group, rng):
    """Each locus stream turned round by its own random amount, and the locus order shuffled."""
    out = []
    for d in docs:
        order = tags(d, group)
        streams = defaultdict(list)
        for w in d:
            streams[group[w]].append(w)
        rng.shuffle(order)
        rot = {}
        for k, st in streams.items():
            r = rng.randrange(len(st))
            rot[k] = st[r:] + st[:r]
        pos = Counter()
        new = []
        for k in order:
            new.append(rot[k][pos[k]])
            pos[k] += 1
        out.append(new)
    return out


def lexo_group(vocab):
    g = {}
    for name, a in AXIOMS.items():
        for w in a["words"]:
            g[w] = name
    return {w: g[w] for w in vocab}


def regroup(vocab, group, rng):
    words = sorted(vocab)
    labels = [group[w] for w in words]
    rng.shuffle(labels)
    return dict(zip(words, labels))


def run(docs, seed: int = 0, shifts: int = SHIFTS, regroups: int = REGROUPS) -> dict:
    rng = random.Random(seed)
    docs = [d for d in docs if len(d) >= 2]
    n = sum(len(d) for d in docs)
    vocab = {w for d in docs for w in d}
    lex = lexo_group(vocab)

    five, one = cost_five(docs, lex), cost_one(docs, lex)
    gain = (five - one) / n
    null = []
    for _ in range(shifts):
        sd = shifted(docs, lex, rng)
        null.append((cost_five(sd, lex) - cost_one(sd, lex)) / n)
    above = sum(1 for g in null if g >= gain)
    a_pass = above == 0

    full = lexo_group(set().union(*[set(a["words"]) for a in AXIOMS.values()]))
    real_b = cost_directions(docs, lex) / n
    rand_b, rand_gain = [], []
    for _ in range(regroups):
        g = regroup(full, full, rng)
        g = {w: g[w] for w in vocab}
        rand_b.append(cost_directions(docs, g) / n)
    for _ in range(max(10, regroups // 10)):
        g = regroup(full, full, rng)
        g = {w: g[w] for w in vocab}
        rand_gain.append((cost_five(docs, g) - cost_one(docs, g)) / n)
    beaten = sum(1 for c in rand_b if c > real_b) / len(rand_b)
    gram = {w: k for k, ws in GRAMMAR.items() for w in ws}
    gram_b = cost_directions(docs, {w: gram[w] for w in vocab}) / n
    gram_beaten = sum(1 for c in rand_b if c > gram_b) / len(rand_b)
    counts = Counter(lex[w] for d in docs for w in d)
    return {
        "texts": len(docs), "locus_words": n, "per_locus": dict(counts),
        "A_five_bits_per_word": five / n, "A_one_bits_per_word": one / n,
        "A_gain": gain, "A_shifted_mean": sum(null) / len(null), "A_shifted_max": max(null),
        "A_shifted_at_or_above": above, "A_pass": a_pass,
        "A_gain_random_groupings_mean": sum(rand_gain) / len(rand_gain),
        "A_gain_random_groupings_range": [min(rand_gain), max(rand_gain)],
        "B_lexomorphia_bits_per_word": real_b,
        "B_random_mean": sum(rand_b) / len(rand_b),
        "B_random_5th_95th": [sorted(rand_b)[len(rand_b) // 20], sorted(rand_b)[-len(rand_b) // 20]],
        "B_share_of_random_beaten": beaten, "B_pass": beaten >= 0.95,
        "B_grammar_reference_bits_per_word": gram_b,
        "B_grammar_share_of_random_beaten": gram_beaten,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--out")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--shifts", type=int, default=SHIFTS)
    ap.add_argument("--regroups", type=int, default=REGROUPS)
    args = ap.parse_args(argv)
    docs = [read_file(f) for f in args.files]
    res = run(docs, args.seed, args.shifts, args.regroups)
    res["files"] = [os.path.basename(f) for f in args.files]
    print(json.dumps(res, indent=1))
    if args.out:
        with open(args.out, "w") as f:
            json.dump(res, f, indent=1)


if __name__ == "__main__":
    main()
