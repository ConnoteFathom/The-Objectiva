"""Word paths: every word in a text as a whole, and where each reference word lands.

Built-in rules only (owner's rule, 2026-10-26: no outside service). The map is shown to the
owner; it does not change what the engine reads or predicts (owner's choice, 2026-10-26).

Where a reference word lands:

    I, me, my, mine, myself         -> the speaker of the turn
    you, your, yours, yourself      -> the one the turn is to: its "to", or else the last
                                       other person who spoke, or else whoever is listening
    we, us, our, let's              -> the speaker and the one addressed (everyone, if no one is)
    he, she, they, him, her, them   -> the last person named before it who is not in this exchange
    it, this, that, these, those    -> the nearest earlier quality or thing: what someone is
                                       ("I was afraid"), a thing after a/the/my ("my job"), a one-word
                                       question ("Kind?"), or the last word of an earlier sentence
                                       ("I love music."). Looks back two turns at most.
    this/that + a word              -> the word after it ("that dress")
    a/the + word + that             -> the word before it ("the man that left")
    that after say/think/know, or   -> not a reference: it only joins two parts
      before I/you/he/...

"What" operators (owner's idea, 2026-10-28) are "what" + who + a verb ("what I think", "what you do",
"what they say") or "what if" + who ("what if we"). Each lands on whoever holds the view and joins one
path through the piece with every other operator of its kind:

    what I ...                      -> subjective: the speaker's own view (Candature)
    what you / he / she / they / it -> objective: a view from outside (Exature)
    what (if) we ...                -> shared: held together (Ambiture)

These rules are simple and can be wrong; the map says which rule placed each word.
"""

from __future__ import annotations

import re
from collections import Counter

from .lexicon import AXIOMS

SELF = {"i", "me", "my", "mine", "myself"}
GROUP = {"we", "us", "our", "ours", "ourselves"}
YOU = {"you", "your", "yours", "yourself", "yourselves", "ya", "u", "y'all", "yall"}
THIRD = {"he", "him", "his", "himself", "she", "her", "hers", "herself",
         "they", "them", "their", "theirs", "themselves"}
THING = {"it", "its", "itself", "this", "that", "these", "those"}
DEMONSTRATIVE = {"this", "that", "these", "those"}

COPULA = {"am", "is", "are", "was", "were", "be", "been", "being", "feel", "feels", "felt", "seem", "seems",
          "seemed", "become", "becomes", "became", "m", "re", "s", "get", "got", "getting"}
SKIP = {"not", "no", "so", "very", "really", "too", "just", "still", "always", "never", "a", "an", "the", "more",
        "less", "quite", "pretty", "all", "being", "getting", "feeling", "of", "such", "truly",
        "totally", "completely", "kinda", "sorta", "ever", "even", "also", "now", "only", "t", "nt"}
DETERMINER = {"a", "an", "the", "my", "your", "his", "her", "our", "their", "its", "some", "every", "any", "no"}
REPORT = {"say", "says", "said", "think", "thinks", "thought", "know", "knows", "knew", "believe", "believes",
          "believed", "hope", "hoped", "mean", "means", "meant", "guess", "sure", "so", "such", "now", "tell",
          "told", "feel", "felt", "realize", "realized", "see", "saw", "hear", "heard", "wish", "glad", "sad",
          "afraid", "true", "fact", "except", "given", "assuming", "seems", "seemed"}
SUBJECT = {"i", "you", "he", "she", "we", "they", "it", "there", "this", "nobody", "everyone", "someone", "no"}
VERBISH = {"is", "was", "were", "are", "s", "will", "would", "can", "could", "should", "must", "might", "may",
           "has", "had", "have", "does", "did", "do", "hurts", "makes", "made", "means", "meant", "sounds",
           "looks", "feels", "felt", "seems", "matters", "works", "helps", "sucks", "happened", "happens",
           "goes", "went", "says", "said", "isn't", "wasn't", "doesn't", "didn't", "won't", "ll", "d"}
TIME = {"last", "next", "ago", "today", "tonight", "yesterday", "tomorrow", "week", "weeks", "month", "months",
        "year", "years", "day", "days", "night", "morning", "once", "twice", "lately", "anymore", "sometimes"}
FUNCTION = (TIME | SELF | GROUP | YOU | THIRD | THING | COPULA | SKIP | DETERMINER | SUBJECT | VERBISH
            | {"and", "or", "but", "if", "when", "then", "than", "as", "at", "by", "for", "from", "in", "into", "on",
               "onto", "out", "over", "to", "up", "down", "with", "without", "about", "after", "before", "because",
               "while", "of", "off", "what", "who", "whom", "which", "where", "why", "how", "here", "there", "yes",
               "yeah", "oh", "ok", "okay", "well", "like", "let", "lets", "let's", "don't", "can't", "im", "ive",
               "dont", "cant", "won't", "wont", "gonna", "wanna", "will", "shall", "am", "ve", "re", "m", "ll",
               "d", "s", "t", "much", "many", "lot", "one", "thing", "things", "something", "anything", "nothing",
               "everything", "way", "again", "back", "away", "around", "through", "along", "until", "though", "although",
               "anyway", "either", "instead", "yet", "else", "enough", "please", "thanks"})

RULES = {
    "self": "I and me land on the speaker",
    "group": "we lands on the speaker and the one addressed",
    "group-all": "we, with no one addressed, lands on the speaker and everyone here",
    "you": "you lands on the one the turn is to",
    "you-last": "you lands on the last other person who spoke",
    "you-none": "no one else has spoken, so you lands on whoever is listening",
    "person": "he, she and they land on the last person named outside this exchange",
    "person-none": "no other person was named before it",
    "thing": "it, this and that land on the nearest earlier quality or thing",
    "thing-none": "nothing was named before it",
    "forward": "this or that before a word points to that word",
    "back": "a/the + word + that: that points back to the word (the man that left)",
    "join": "not a reference: here that only joins two parts",
    "subjective": "what I …: a subjective path, the speaker's own view (Candature)",
    "objective": "what you, he, she, they or it …: an objective path, a view from outside (Exature)",
    "shared": "what (if) we …: a shared path, a view held together (Ambiture)",
}

# Which path each operator's subject puts it on.
WHAT_PATH = {"i": "subjective", "we": "shared", "us": "shared", "you": "objective", "ya": "objective", "u": "objective",
             "he": "objective", "she": "objective", "they": "objective", "it": "objective", "people": "objective"}
WHAT_SKIP = {"if", "do", "does", "did", "would", "will", "can", "could", "should", "might", "must"}

_TOKEN = re.compile(r"[A-Za-z]+(?:['’][A-Za-z]+)*")
_STOP = re.compile(r"[.!?;:\n]")


def _norm(w: str) -> str:
    return w.lower().replace("’", "'")


def _split(word: str) -> tuple[str, str]:
    """A token and its contraction: "that's" -> ("that", "s"), "I'm" -> ("i", "m"), "don't" -> ("don't", "")."""
    w = _norm(word)
    if w in ("let's",):
        return "let's", ""
    if "'" in w:
        base, suf = w.split("'", 1)
        if suf in ("m", "re", "s", "ve", "ll", "d") and base:
            return base, suf
    return w, ""


def _axiom(word: str) -> str | None:
    for name, a in AXIOMS.items():
        if word in a["words"]:
            return name
    return None


def _tokens(text: str) -> list[dict]:
    """Words with their place, sentence number and contraction."""
    out, sent, last = [], 0, 0
    for m in _TOKEN.finditer(text):
        if _STOP.search(text, last, m.start()):
            sent += 1
        last = m.end()
        base, suf = _split(m.group())
        out.append({"w": _norm(m.group()), "base": base, "suf": suf, "start": m.start(), "end": m.end(),
                    "sent": sent, "raw": m.group()})
    return out


def _content(t: dict) -> bool:
    return t["base"] not in FUNCTION and not t["suf"] and len(t["base"]) > 1


def _run(toks: list[dict], i: int) -> tuple[str, int] | None:
    """Up to two content words from i on, in one sentence: ("red dress", index of the last one)."""
    words, j = [], i
    while j < len(toks) and len(words) < 2 and toks[j]["sent"] == toks[i]["sent"] and _content(toks[j]):
        words.append(toks[j]["base"])
        j += 1
    return (" ".join(words), j - 1) if words else None


def _candidates(toks: list[dict], text: str, names: set[str]) -> list[tuple[int, str, str]]:
    """Qualities and things named in a turn: (token index, phrase, how it was found)."""
    out: list[tuple[int, str, str]] = []
    for i, t in enumerate(toks):
        starts = []
        if t["suf"] in ("m", "re") or (t["suf"] == "s" and t["base"] in SUBJECT | THING | {"what", "who", "he", "she"}) \
                or t["base"] in COPULA:
            starts.append(i + 1)
        if t["base"] in DETERMINER:
            starts.append(i + 1)
        for s in starts:
            while s < len(toks) and toks[s]["sent"] == t["sent"] and (
                    toks[s]["base"] in SKIP | DETERMINER
                    or (toks[s]["base"] in ("kind", "sort") and s + 1 < len(toks) and toks[s + 1]["base"] == "of")):
                s += 1
            if s < len(toks) and toks[s]["sent"] == t["sent"] and toks[s]["base"] not in names:
                r = _run(toks, s)
                if r:
                    out.append((r[1], r[0], "named"))
    by_sent: dict[int, list[int]] = {}
    for i, t in enumerate(toks):
        by_sent.setdefault(t["sent"], []).append(i)
    for idx in by_sent.values():
        words = [toks[i] for i in idx]
        end = text[words[-1]["end"]:words[-1]["end"] + 2]
        if len(words) <= 3 and "?" in end and all(_content(w) for w in words):  # "Kind?"
            out.append((idx[-1], " ".join(w["base"] for w in words), "named"))
        tail = [i for i in idx if _content(toks[i]) and toks[i]["base"] not in names]
        if tail:
            out.append((tail[-1], toks[tail[-1]]["base"], "last"))
    return sorted(set(out))


def _what(toks: list[dict], i: int, names: set[str]) -> tuple[int, int] | None:
    """A "what" operator at toks[i]: (index of its subject, index of its last word), or None.
    "what I think", "what do you say", "what if we" ("what if" + who is complete on its own)."""
    j, cond = i + 1, False
    while j < len(toks) and toks[j]["sent"] == toks[i]["sent"] and toks[j]["base"] in WHAT_SKIP and j - i <= 2:
        cond = cond or toks[j]["base"] == "if"
        j += 1
    if j >= len(toks) or toks[j]["sent"] != toks[i]["sent"]:
        return None
    subj = toks[j]["base"]
    if subj not in WHAT_PATH and subj not in names:
        return None
    if toks[j]["suf"]:  # "what I'm", "what you're": the contraction is the verb
        return j, j
    last = j + 1 if j + 1 < len(toks) and toks[j + 1]["sent"] == toks[i]["sent"] else None
    if last is None:
        return (j, j) if cond else None
    return j, last


def word_paths(turns: list[dict]) -> dict:
    """The map for turns [{"speaker", "text", "to"?}]: the turns, every reference and where it
    lands, and every word with its count, axiom, turns, speakers and landings.

    Each turn also lists its words ("tokens": place in the text and a key, so the same word has the
    same key), and each reference names the places it lands ("targets"): "s3" is the speaker of
    turn 3 and "w3.5" the sixth word of turn 3. The page draws the net of a word from these."""
    names = {_norm(t["speaker"]) for t in turns} | {_norm(t["to"]) for t in turns if t.get("to")}
    names_shown = {_norm(t["speaker"]): t["speaker"] for t in turns}
    names_shown.update({_norm(t["to"]): t["to"] for t in turns if t.get("to")})
    words: dict[str, dict] = {}
    refs: list[dict] = []
    out_turns: list[dict] = []
    mentions: list[tuple[int, int, str]] = []  # (turn, token, person) in order
    cands: list[list[tuple[int, str, str]]] = []
    last_turn: dict[str, int] = {}  # each person's latest turn so far, 1-based

    def person(name: str | None, before: tuple[int, int]) -> list[str]:
        """Where a person is on the page: their latest turn so far, else the latest mention of their name."""
        if not name:
            return []
        if _norm(name) in last_turn:
            return [f"s{last_turn[_norm(name)]}"]
        seen = [m for m in mentions if (m[0], m[1]) < before and _norm(m[2]) == _norm(name)]
        return [f"w{seen[-1][0] + 1}.{seen[-1][1]}"] if seen else []

    for n, turn in enumerate(turns):
        text, speaker = turn["text"], turn["speaker"]
        others = [t["speaker"] for t in turns[:n] if _norm(t["speaker"]) != _norm(speaker)]
        to = turn.get("to") or (others[-1] if others else None)
        to_rule = "you" if turn.get("to") else ("you-last" if to else "you-none")
        last_turn[_norm(speaker)] = n + 1
        toks = _tokens(text)
        out_turns.append({"n": n + 1, "speaker": speaker, "key": _norm(speaker), "to": turn.get("to"), "text": text,
                          "tokens": [{"s": t["start"], "e": t["end"], "k": t["base"]}
                                     for t in toks]})
        cands.append(_candidates(toks, text, names))
        for i, t in enumerate(toks):
            if t["base"] in names and t["w"] != "i":
                mentions.append((n, i, names_shown[t["base"]]))
        for i, t in enumerate(toks):
            b = t["base"]
            kind = lands = rule = None
            targets: list[str] = []
            op = _what(toks, i, names) if b == "what" and not t["suf"] else None
            if op:
                subj = toks[op[0]]["base"]
                kind = rule = WHAT_PATH.get(subj, "objective")
                if subj == "i":
                    lands, targets = speaker, [f"s{n + 1}"]
                elif subj in ("we", "us"):
                    lands = f"{speaker} and {to}" if turn.get("to") else f"{speaker} and everyone here"
                    targets = [f"s{n + 1}"] + (person(to, (n, i)) if turn.get("to") else [])
                elif subj in YOU:
                    lands, targets = to or "whoever is listening", person(to, (n, i))
                elif subj in names:
                    lands, targets = names_shown[subj], person(names_shown[subj], (n, i))
                elif subj in THIRD:  # he, she, they: as for those words on their own
                    near = [m for m in mentions if (m[0], m[1]) < (n, i) and _norm(m[2]) not in (_norm(speaker), _norm(to or ""))]
                    past = [t2["speaker"] for t2 in turns[:n] if _norm(t2["speaker"]) not in (_norm(speaker), _norm(to or ""))]
                    lands = near[-1][2] if near else (past[-1] if past else toks[op[0]]["raw"])
                    targets = [f"w{near[-1][0] + 1}.{near[-1][1]}"] if near else person(past[-1], (n, i)) if past else []
                else:
                    lands = toks[op[0]]["raw"]
                phrase = text[t["start"]:toks[op[1]]["end"]]
            elif b in SELF:
                kind, lands, rule = "self", speaker, "self"
                targets = [f"s{n + 1}"]
            elif b in GROUP or b == "let's":
                kind = "group"
                lands, rule = (f"{speaker} and {to}", "group") if turn.get("to") or (to and len(names) == 2) \
                    else (f"{speaker} and everyone here", "group-all")
                targets = [f"s{n + 1}"] + (person(to, (n, i)) if rule == "group" else [])
            elif b in YOU:
                kind, lands, rule = "you", to or "whoever is listening", to_rule
                targets = person(to, (n, i))
            elif b in THIRD:
                kind = "person"
                near = [m for m in mentions if (m[0], m[1]) < (n, i) and _norm(m[2]) not in (_norm(speaker), _norm(to or ""))]
                past = [t2["speaker"] for t2 in turns[:n] if _norm(t2["speaker"]) not in (_norm(speaker), _norm(to or ""))]
                who = near[-1][2] if near else (past[-1] if past else None)
                lands, rule = (who, "person") if who else (None, "person-none")
                if near:
                    targets = [f"w{near[-1][0] + 1}.{near[-1][1]}"]
                elif who:
                    targets = person(who, (n, i))
            elif b in THING:
                kind = "thing"
                prev = toks[i - 1] if i and toks[i - 1]["sent"] == t["sent"] else None
                nxt = toks[i + 1] if i + 1 < len(toks) and toks[i + 1]["sent"] == t["sent"] else None
                if b == "that" and ((prev and prev["base"] in REPORT) or (nxt and (nxt["base"] in SUBJECT or nxt["base"] in names))):
                    lands, rule = None, "join"
                elif b == "that" and prev and _content(prev) and i > 1 and toks[i - 2]["base"] in DETERMINER \
                        and toks[i - 2]["sent"] == t["sent"]:
                    lands, rule = prev["base"], "back"
                    targets = [f"w{n + 1}.{i - 1}"]
                elif b in DEMONSTRATIVE and not t["suf"] and nxt and _content(nxt) and nxt["base"] not in VERBISH \
                        and not nxt["base"].endswith("ed"):
                    run = _run(toks, i + 1)
                    lands, rule = run[0], "forward"
                    targets = [f"w{n + 1}.{run[1]}"]
                else:
                    found = None
                    for back in range(0, 3):
                        m = n - back
                        if m < 0:
                            break
                        pool = [c for c in cands[m] if back or c[0] < i]
                        if not back:  # in its own sentence only qualities and things named, not the last word
                            pool = [c for c in pool if c[2] == "named" or toks[c[0]]["sent"] < t["sent"]]
                        if pool:
                            found = pool[-1][1]
                            targets = [f"w{m + 1}.{pool[-1][0]}"]
                            break
                    lands, rule = (found, "thing") if found else (None, "thing-none")
            if kind:
                refs.append({"id": f"w{n + 1}.{i}", "turn": n + 1, "start": t["start"], "end": t["end"], "word": t["raw"],
                             "kind": kind, "lands": lands, "rule": rule, "targets": targets})
                if op:
                    refs[-1].update(phrase=phrase, words=[f"w{n + 1}.{j}" for j in range(i, op[1] + 1)])
            key = t["w"]
            e = words.setdefault(key, {"word": key, "count": 0, "axiom": _axiom(b) or _axiom(key), "turns": [],
                                       "speakers": [], "lands": Counter()})
            e["count"] += 1
            if n + 1 not in e["turns"]:
                e["turns"].append(n + 1)
            if speaker not in e["speakers"]:
                e["speakers"].append(speaker)
            if kind:
                e["lands"][lands or ("(joins two parts)" if rule == "join" else "(nothing before it)")] += 1
    for e in words.values():
        e["lands"] = dict(e["lands"].most_common())
    for r in refs:  # each operator's path: every operator of its kind, in order
        if r["kind"] in RULES and r.get("phrase"):
            r["path"] = [x["id"] for x in refs if x["kind"] == r["kind"] and x.get("phrase")]
    return {"turns": out_turns, "refs": refs, "words": list(words.values()), "rules": RULES}
