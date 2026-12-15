"""Reader v3 (2026-12-15): read the one self that is at stake in a person's own words.

Why a new reader. Steps 1 and 2 of the outside-ruler test showed the math holds but the reader
does not track real people. Looking only at how the old reader behaves (never at who relapsed),
three faults stand out:

  1. It hears only "I am X". On r/stopdrinking it found a self-word for 479 of 897 people, about
     two per person, and most of those were passing moods ("excited") that always come home.
  2. Every word is its own self, so the self that matters (here: being sober) is split into
     many cells or never heard, and the share "not coming home" mixes it with everything else.
  3. Time is one unit per line and every self is left to settle for 400 units, so nearly every
     cell comes home and the reading is almost always 0.

Reader v3 fixes all three for one named self, fixed before any data is read:

  * One cell, SOBER: the person's sober self. Everything they say about drinking, in the first
    person, is a record on that one cell, so repetition builds the hold or the "not".
  * More ways of saying it than "I am": what one does ("I didn't drink", "I drank last night"),
    wants ("I want a drink"), stops ("I quit drinking", "I can't stop"), leaves behind ("I used
    to drink", "I'm no longer sober") and the subreddit's own pledge ("IWNDWYT").
  * Real time between posts (one unit = one day), no settling: the reading is taken at the last
    post, where the person stands, against the proved home threshold (lean/Threshold.lean).

Records, in the app's own terms (objectiva/text.py):

    told true   (Candature) I'm sober, I'm clean, I didn't drink, I won't drink today, I quit
                drinking, I don't want to drink, I used to drink, IWNDWYT
    told false  (Exature)   I drank, I'm drinking, I relapsed, I slipped, I'm drunk, I'm
                hungover, I want / need / crave a drink, I can't stop drinking, I'm not sober
    left behind (Eclipse)   I used to be sober, I'm no longer sober, I lost my sobriety
                            (the sober self is still held, through the "not": told true once,
                            told false twice, as the app does)
    none                    questions, "if" / "when" clauses (a condition, not a statement),
                            clauses with no "I", and "I'm an alcoholic" (in recovery this is
                            often said by people staying sober, so it is read as neither)

A clause is one piece of a sentence (split at . ; ! , and/but/...), as in the app. Each clause
gives at most one record. Two "not"s cancel, as in the app (lean/Knot.lean, not_not).

These are modeling choices, fixed and committed before the pre-registered run
(experiments/relapse-v3/PREREG.md). They name drinking words because the ruler is about
drinking; the same build (one named self, actions as well as "I am", real time) carries over to
any self whose words can be listed in advance.
"""

from __future__ import annotations

import re

from objectiva.text import ClauseReading, expand, negations
from objectiva.lexicon import tokenize

SOBER = "sober"

# being sober, said with "I am / feel / stay / have been ..."
SOBER_WORDS = {"sober", "sobriety", "clean", "dry", "abstinent", "teetotal", "teetotaler", "nondrinker",
               "non-drinker", "af", "alcohol-free"}
# drinking itself, as a deed or a state
DRINK_WORDS = {"drink", "drinks", "drank", "drunk", "drinking", "booze", "boozing", "boozed", "relapse",
               "relapsed", "relapsing", "slip", "slipped", "slipping", "binge", "binged", "bingeing", "binging",
               "hungover", "wasted", "buzzed", "tipsy", "caved", "cave", "caving"}
# a drink by name counts only when it was had: "I had two beers", not "I poured the wine out"
BEVERAGE = {"beer", "beers", "wine", "wines", "vodka", "whiskey", "whisky", "bourbon", "gin", "rum", "tequila",
            "shot", "shots", "cocktail", "cocktails", "booze", "pint", "pints", "bottle", "bottles"}
HAD = {"had", "have", "having", "has", "grabbed", "ordered", "opened", "bought", "downed", "chugged", "finished"}
# drinks that are not alcohol: "I drink tea now" says nothing against the sober self
NOT_ALCOHOL = {"tea", "coffee", "water", "soda", "seltzer", "na", "non-alcoholic", "nonalcoholic", "kombucha",
               "juice", "mocktail", "mocktails", "milk", "pop", "sparkling", "lacroix", "decaf"}
# reaching for a drink: a "not" said from inside
WANT = {"want", "wanted", "wanting", "need", "needed", "crave", "craved", "craving", "miss", "missed", "urge"}
# stopping turns a drinking word round: "I quit drinking" is a hold, "I can't stop" is a "not"
STOP = {"stop", "stopped", "stopping", "quit", "quitting", "quitted", "done", "avoid", "avoided", "resist",
        "resisted", "skip", "skipped", "refuse", "refused", "without", "hate", "hated", "sick", "tired"}
GIVE_UP = re.compile(r"\b(give|gave|giving|given)\s+up\b")
# a self left behind
USED_TO = re.compile(r"\bused\s+to\b")
NO_LONGER = re.compile(r"\bno\s+longer\b|\banymore\b|\bany\s+more\b")
LOST = re.compile(r"\b(lost|broke|broken|ended|reset)\s+(my\s+)?(sobriety|streak|sober)")
PLEDGE = re.compile(r"\biwndwyt\b|\bi\s+will\s+not\s+drink\s+with\s+you\s+today\b|\bi\s+won'?t\s+drink\s+with\s+you\s+today\b")
CONDITION = {"if", "when", "whenever", "unless", "whether", "until", "before"}
ALCOHOLIC = {"alcoholic", "alcoholics", "addict"}
PEOPLE = {"i", "you", "we", "he", "she", "they", "it"}

_SPLIT = re.compile(r"[.;!]+|,\s*|\n+|\b(?:but|and|yet|although|though|while|whereas)\b", re.I)


def _record(text: str, polarity: bool, kind: str) -> ClauseReading:
    if kind == "left":
        return ClauseReading(text, "internal", True, SOBER, "left_behind")
    return ClauseReading(text, "internal", not polarity, SOBER, "told_true" if polarity else "told_false")


def read_clause(clause: str) -> ClauseReading | None:
    """One record on the sober self, or None."""
    raw = clause.strip()
    low = raw.lower().replace("’", "'")
    if not low:
        return None
    if PLEDGE.search(low):
        return _record(raw, True, "told")
    toks = expand(tokenize(low))
    if not toks or "i" not in toks:
        return None
    lead = toks[:toks.index("i")]
    if any(t in CONDITION for t in lead):  # "if I drink tonight ...": a condition, not a statement
        return None
    rest = toks[toks.index("i"):]
    words = set(rest)
    flip = negations(rest) % 2 == 1  # two "not"s cancel
    if words & NOT_ALCOHOL:
        return None
    sober = words & SOBER_WORDS
    drink = words & DRINK_WORDS
    had = [i for i, t in enumerate(rest) if t in BEVERAGE and any(h in HAD for h in rest[:i])]
    if had:
        drink = drink | {rest[had[0]]}
    if words & ALCOHOLIC and not sober and not drink:
        return None
    if LOST.search(low) or (sober and (USED_TO.search(low) or NO_LONGER.search(low))):
        return _record(raw, True, "left")  # the sober self, defined by what it is not
    if drink and (USED_TO.search(low) or NO_LONGER.search(low)):
        return _record(raw, True, "told")  # the drinking self left behind holds the sober one
    if sober:
        return _record(raw, not flip, "told")
    if drink:
        first_drink = min(i for i, t in enumerate(rest) if t in drink)
        stop = any(t in STOP for t in rest[:first_drink]) or bool(GIVE_UP.search(" ".join(rest[:first_drink])))
        want = any(t in WANT for t in rest[:first_drink]) or "urge" in words or "craving" in words
        polarity = False  # drinking, said plainly, is a "not" on the sober self
        if stop:
            polarity = True  # stopping it is a hold
        if flip:
            polarity = not polarity  # "I didn't drink", "I can't stop drinking"
        if want and not stop:
            polarity = flip  # "I want a drink" is a "not", "I don't want to drink" a hold
        return _record(raw, polarity, "told")
    return None


def read_post(text: str) -> list[ClauseReading]:
    """All the records on the sober self in one post, in order. Questions are left out."""
    out = []
    for sentence in re.split(r"(?<=[.!?])\s+|\n+", text):
        if "?" in sentence:
            continue
        subject = None
        for clause in _SPLIT.split(sentence):
            if not clause or not clause.strip():
                continue
            toks = expand(tokenize(clause))
            person = next((t for t in toks if t in PEOPLE), None)
            if person is None and subject == "i":
                clause = "I " + clause.strip()  # "I gave in and drank": the "I" carries on
            elif person is not None:
                subject = person
            if clause:
                r = read_clause(clause)
                if r is not None:
                    out.append(r)
    return out
