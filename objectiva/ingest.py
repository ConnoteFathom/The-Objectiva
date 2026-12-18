"""Reading real conversations: from raw turns to the lines the engine takes.

Real talk is full of things the engine's reader would turn into noise: "The dialogue is flat"
would become a cell called "dialogue flat", and "I'm" a cell called "i'm good writer". So this
keeps only the identity statements, as the coding guide's Step 1 asks, and rewrites them:

    Sam:   "Honestly I think I'm a decent writer, I've been at it ten years."
        -> Sam: I am a decent writer.
    Riley (replying to Sam): "No offense, but you're not a good writer. The dialogue is flat."
        -> Riley>Sam: You are not a good writer.
    Jo: "Riley's right, Sam isn't a good writer yet."
        -> Jo>Sam: You are not a good writer.

A statement is a clause whose subject is I, you, we or a participant's name, followed by am,
are or is, an optional not, and a short description (four words at most, after fillers such as
"really" or "a" are dropped). "You" goes to whoever the turn replies to (or the one other
person, when there are two); a name goes to that person. Statements about "he", "she" or
"they", in the past tense, or longer than a description are left out, and so are statements
inside a condition or side remark ("if you are tired", "the part where I am behind"): only
words like "so", "honestly" or "I think" may come before the subject. What someone has left
behind is kept as "no longer", a self described by what it is not, which the engine reads as
Defined by what it is not (Eclipse): "I stopped drinking" -> Sam: I am no longer drinking.,
"I used to be a bartender" -> Sam: I am no longer a bartender. Every line keeps the
text it came from, so it can be checked by eye. The anchor forms ("I will be what I am", "You
must be what I am") are kept as they are.

Synonyms are not merged ("decent writer" and "good writer" stay apart); the page lets you edit
the lines before using them.
"""

from __future__ import annotations

import re

MAX_WORDS = 4
CONTRACTIONS = [
    (r"\b(can)'?t\b", r"\1not"), (r"\bwon't\b", "will not"), (r"\b(\w+)n't\b", r"\1 not"),
    (r"\bi'm\b", "I am"), (r"\bim\b", "I am"), (r"\b(you|we|they)'re\b", r"\1 are"),
    (r"\b(he|she|it|that|there|what|who|everything|nothing|everyone|nobody)'s\b", r"\1 is"),
    (r"\b(i|you|we|they|he|she)'ll\b", r"\1 will"), (r"\b(i|you|we|they)'ve\b", r"\1 have"),
    (r"\b(i|you|we|they|he|she)'d\b", r"\1 would"),
]
# forum shorthand and set phrases, written out so the reader sees what is meant
PHRASES = [
    (r"\b(am|are|is) NTA\b", r"\1 not an asshole"), (r"\b(am|are|is) YTA\b", r"\1 an asshole"),
    (r"\b(am|are|is)( not)?( the)? (AH|TA)\b", r"\1\2 an asshole"),
    (r"(?i)\b(kind|sort) of\s+", ""), (r"(?i)\bspot on\b", "correct"),
    (r"(?i)\bnext of kin\b", "next-of-kin"),
]
ARTICLES = {"a", "an", "the"}
FILLERS = {"really", "just", "actually", "truly", "literally", "totally", "definitely", "still",
           "even", "quite", "pretty", "so", "very", "always", "honestly", "kinda", "sorta", "basically", "simply",
           "completely", "absolutely", "extremely", "super", "genuinely", "fully", "entirely", "utterly", "seriously",
           "incredibly", "somewhat", "rather", "fairly", "too", "way", "also", "perfectly", "only", "damn", "fucking",
           "freaking", "bloody", "such", "much", "now", "finally", "personally", "often", "usually", "probably", "currently",
           "already"}
TRAILING = {"yet", "anymore", "though", "either", "too", "lol", "haha", "tbh", "imo", "honestly", "then", "now",
            "here", "really", "ok", "okay", "right"}
NOT_A_DESCRIPTION = {"going", "gonna", "trying", "about", "here", "there", "in", "on", "at", "to", "from", "with",
                     "saying", "done", "back", "out", "off", "sure", "sorry", "not", "that", "this", "it", "talking",
                     "asking", "telling", "being", "getting", "doing", "looking", "like", "all", "also", "who", "what",
                     "where", "how", "why"}
# "a message away", "almost home": where someone is, not who
PLACES = {"away", "home", "around", "outside", "inside", "over", "late", "early", "ahead", "behind", "close", "nearby",
          "back"}
# "okay my friend", "alright mate": who is being spoken to, not part of the description
VOCATIVES = {"friend", "mate", "man", "dude", "bro", "buddy", "pal", "sir", "fam", "sis", "brother", "sister"}
# words ending in -ing that describe someone rather than say what they are doing
QUALITIES = {"caring", "loving", "boring", "amazing", "charming", "interesting", "annoying", "outstanding", "willing",
             "daring", "trusting", "forgiving", "demanding", "giving", "promising", "striking",
             "easygoing", "outgoing", "hardworking", "uncaring", "unwilling", "disgusting", "inspiring"}
# nouns that happen to end in -ing
ING_NOUNS = {"thing", "something", "nothing", "everything", "anything", "being", "sibling", "darling", "evening",
             "morning", "ceiling", "offspring", "string", "wedding", "pudding", "viking", "duckling", "earring"}
NUMBERS = {"one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve",
           "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen", "twenty", "thirty",
           "forty", "fifty", "sixty", "seventy", "eighty", "ninety", "hundred"}
# "we are required to sign", "I am allowed to rest": what someone has to or may do, not who they are
BEFORE_TO = {"able", "unable", "supposed", "allowed", "welcome", "free", "likely", "unlikely", "about", "due", "meant"}
# "I am someone who ...": says nothing until the part that was cut
EMPTY = {"someone", "somebody", "one", "person", "type", "sort"}
# words that may come before the subject of a statement: "So you are kind", "Honestly I am tired".
# Anything else ("if you are", "when I am", "the part that I am") makes it a condition or a
# side remark, not a claim about who someone is.
LEAD_INS = {"so", "now", "yes", "yeah", "yep", "no", "nope", "well", "honestly", "ok", "okay", "oh", "look", "listen",
            "remember", "nta", "yta", "esh", "nah", "bro", "dude", "man", "lol", "haha", "edit", "update", "tbh",
            "imo", "arguably", "maybe", "perhaps", "seriously", "sorry", "also", "still", "just", "even", "hey", "op",
            "btw", "actually", "basically", "clearly", "obviously", "anyway", "anyways", "personally", "frankly",
            "truly", "literally", "really", "definitely", "right", "today", "again", "plus", "trust", "me", "lmao",
            "and", "but", "though", "hell", "hello", "hi", "dear", "guys", "girl", "friend", "sir", "mate", "agreed",
            "true", "exactly", "wow", "damn", "yes", "fine"}
OPINION = re.compile(r"\bi\s+(?:really\s+|honestly\s+|truly\s+|just\s+)?(?:think|feel|know|guess|believe|mean|swear|admit|promise|bet)\b(?:\s+that)?",
                     re.I)
COORDINATE = re.compile(r"\b(?:and|but|so|or|yet|plus)\b|\s[-–—]\s", re.I)
CUT = re.compile(r"\s+(?:because|cause|cuz|coz|bc|since|when|where|if|so that|unless|every|each|until|til|till|who|which|that|than|and|or|for|to|at|in|on|with|of|about|by|as|i|you|we|he|she|they)\b.*",
                 re.I)
SENTENCES = re.compile(r"[^.!?;:()\n]+[.!?;:()\n]*")
CLAUSES = re.compile(r",\s*(?:but|and|so|though)?\s*|\s+\bbut\b\s+|\s+\bthough\b\s+", re.I)
# "I will be what I am", "you must be what I am", and in a poem "we will be what it is"
ANCHOR = re.compile(r"^(i|you|we)\s+(will|must)\s+be\s+what\s+(i|you|we|it)\s+(am|are|is)$", re.I)
UNIVERSAL = re.compile(r"^(nothing|everything)\s+is\s+(not\s+)?([a-z]+)$", re.I)
WORD = re.compile(r"[a-z][a-z'-]*", re.I)
# "I stopped drinking", "I have quit smoking", "I used to be a bartender": what someone no longer is
LEFT_BEHIND = re.compile(r"\b(i|we)\s+(?:have\s+|had\s+)?(?:(?:finally|just|completely|already|totally|eventually|recently)\s+)?"
                         r"(stopped|quit|gave\s+up|used\s+to\s+be|used\s+to)\b(.*)$", re.I)
# "I stopped trying to ...", "I quit going ...": the doing that was left behind is in the part that was cut
VAGUE_DOING = {"trying", "going", "getting", "doing", "being", "having"}
WHEN = re.compile(r"\s+(?:last|ago|over|after|years?|months?|weeks?|days?|yesterday|today|recently|altogether|cold)\b.*", re.I)


def expand(text: str) -> str:
    """Contractions written out: "I'm not" -> "I am not", "isn't" -> "is not". "What I am" used as
    the one who speaks is read as "I" ("What I am is lost" -> "I am lost", see _what_i_am)."""
    s = text.replace("’", "'").replace("‘", "'")
    for pat, rep in CONTRACTIONS:
        s = re.sub(pat, rep, s, flags=re.I)
    for pat, rep in PHRASES:
        s = re.sub(pat, rep, s)
    return WHAT_SUBJECT.sub(_what_i_am, s)


# "What I am" as the one who speaks (the owner's reading of a song from the Asis anchor, 2026-12-10):
# "What I am is lost" says "I am lost", "What I am will be forgotten" says "I will be forgotten". It is
# read that way only where it starts a clause, comes before a helping verb or is written "What" mid-line,
# and never after "be", "is",
# "become" and the like, so "I will be what I am" (Asis) and "lost is what I am" keep their own reading.
WHAT_SUBJECT = re.compile(r"(?P<before>(?:\b[\w']+[ \t]+)?)\bwhat[ \t]+(?P<who>i|you|we)[ \t]+(?:am|are)[ \t]+(?P<next>[\w']+)", re.I)
_BE_FORMS = {"be", "is", "am", "are", "was", "were", "been", "being", "become", "became", "becomes", "of"}
_CLAUSE_START = {"and", "but", "so", "or", "yet", "then", "now", "oh", "even", "who", "that", "when", "if", "until",
                 "til", "till", "because", "cause", "since", "while", "though", "although", "where", "why", "how"}
_HELPERS = {"is": None, "was": "was", "has": "have", "does": "do", "do": "do", "have": "have", "had": "had",
            "did": "did", "will": "will", "would": "would", "can": "can", "cannot": "cannot", "could": "could",
            "should": "should", "shall": "shall", "might": "might", "must": "must", "may": "may", "used": "used"}


def _what_i_am(m: re.Match) -> str:
    before, who, nxt = m.group("before"), m.group("who"), m.group("next")
    prev = before.strip().lower()
    if prev in _BE_FORMS or (m.group("next").lower().endswith("ing") and m.group("next").lower() not in _HELPERS):
        return m.group(0)  # "what I am saying": the self is doing something, not standing for "I"
    helper = nxt.lower()
    capital = m.group(0)[len(before):][:1] == "W"  # "frankly What I am stopped": a capital mid-line marks the swap
    if helper not in _HELPERS and prev and prev not in _CLAUSE_START and not (capital and not helper.endswith("ing")):
        return m.group(0)  # "I know what I am doing": a question folded into the sentence
    me = "I" if who.lower() == "i" else who
    if helper == "is":
        return f"{before}{me} {'am' if me == 'I' else 'are'}"
    if helper == "was" and me != "I":
        return f"{before}{me} were"
    return f"{before}{me} {_HELPERS.get(helper) or nxt}"


def _description(rest: str, loose: bool = False) -> str | None:
    """"a really good writer, I think" -> "a good writer"; "" when nothing follows; None when it is not a description.

    `loose` (songs, poems and scripts) also keeps "the god of the gaps" whole, where talk would cut it at "of"."""
    if re.match(r"\s*\d", rest):
        return None  # "I am 5 years older than you", "I am 20": ages and amounts
    full = rest.strip()
    if loose:  # "all up in a frenzy", "out of hesitation", "in love": a state someone is in
        m = IN_STATE.match(full)
        if m and m.group(2).lower() not in PLACES | NOT_A_STATE:
            return re.sub(r"\s+", " ", m.group(1).lower())
    rest = CUT.sub("", full)
    after = full[len(rest):].strip()
    if loose and re.match(r"(?i)the\b", rest.strip()) and re.match(r"(?i)of\s", after):
        rest = rest + " of " + CUT.sub("", " " + after[3:]).strip()
    words = [w.lower() for w in WORD.findall(rest)]
    cut = full[len(rest):].strip().lower()
    article = words.pop(0) if words and words[0] in ARTICLES else None
    if article == "a" and words[:1] in (["little"], ["lot"], ["bit"]):
        words, article = words[1:], None  # "a little more forgiving", "a lot older"
    while words and words[0] in FILLERS | ARTICLES:
        w = words.pop(0)
        if w in ("a", "an") and not article:
            article = w  # "now a single mom" keeps its "a"
    while words and words[-1] in TRAILING | FILLERS:
        words.pop()
    if len(words) > 1 and words[0] == "all":
        words.pop(0)  # "we are all your next of kin": all of us, not part of the description
    if len(words) > 1 and words[-1] in VOCATIVES and (words[-2] == "my" or not article):
        words = words[:-2] if words[-2] == "my" else words[:-1]  # "a good man" keeps its man
    if not words:
        return "" if not rest.strip(" .!?") or not article else None
    if words in (["more"], ["less"]) or words[0] in NOT_A_DESCRIPTION | NUMBERS or len(words) > MAX_WORDS or {"am", "is", "are"} & set(words):
        return None
    if cut.startswith("to ") and (words[-1] in BEFORE_TO or words[-1].endswith("ed")):
        return None  # "we are required to sign", "I am allowed to rest"
    if words[-1] in EMPTY and cut.startswith(("who", "that", "which", "where")):
        return None
    if article == "the" and rest != full and not (loose and re.match(r"(?:where|who|which|that)\b", cut)):
        return None  # "the plain version of her sister": only says something with what was cut
        # (in a song or poem "I am the line where all something and nothing meet" is still "the line")
    if words[-1] in PLACES or words[0] in PLACES:
        return None
    if any((len(w) >= 5 and w.endswith("ing") or w.endswith("in'")) and w not in QUALITIES | ING_NOUNS for w in words):
        return None  # "you are thinking", "I am kidding", "I am going home": doing, not being
    return " ".join([article, *words] if article in ("a", "an") else words)


IN_STATE = re.compile(r"(?:all\s+)?(?:up\s+)?((?:in(?:\s+an?)?|out\s+of)\s+([a-z]+))\s*[.!,]?\s*$", re.I)
NOT_A_STATE = {"town", "bed", "school", "class", "work", "time", "case", "fact", "general", "order", "it", "this", "that",
               "here", "there", "my", "your", "his", "her", "their", "our", "me", "you", "them", "us", "a", "an", "the"}
# "Not like before when I was empty": a self described by what it has stopped being
# "I will be forgotten", "you will be fine": what someone will be, read in songs and scripts as a claim
# "I will become the enemy", "you have now become a ghoul": in a song, who someone is (or is turning into)
FUTURE = re.compile(r"\b(i|you|we)\s+(?:will\s+be|(?:will|have)\s+(?:now\s+|just\s+|finally\s+)?become)\b(?!\s+what\b)", re.I)
# "A ghoul is what you have now become", "kind is what I am": the description put first
# (but "If this is / What we are" is a condition, not "we are if this")
PUT_FIRST = re.compile(r"^(?!(?:if|when|whether|because|since|as|unless|though|although)\b)(?P<what>.+?)\s+is\s+what\s+(?P<who>i|you|we)\s+(?:have\s+)?(?:now\s+|just\s+|finally\s+)?(?:become|became|am|are)\s*[.!]?$", re.I)
# words that show a line is about someone in the conversation, so a line with them that gave no
# statement is listed as left out rather than dropped without a word
PERSONAL = re.compile(r"\b(?:i|me|my|myself|mine|you|your|yourself|yours|we|us|our|ourselves)\b", re.I)
# "I don't even know who I used to be": the same lost self as "I used to know myself"
LOST_SELF = re.compile(r"\bi\s+(?:do\s+not|cannot|no\s+longer)\s+(?:even\s+|really\s+|just\s+)?know\s+(?:who\s+i\s+(?:am|was|used\s+to\s+be)|myself)\b", re.I)
NOT_LIKE_BEFORE = re.compile(r"\b(?:not|no\s+longer)\s+like\s+(?:before|back\s+then|then)\s*,?\s+when\s+i\s+was\s+(.*)$", re.I)


def _doing(verb: str) -> str:
    """"know" -> "knowing", "live" -> "living", "lie" -> "lying"."""
    if verb.endswith("ie"):
        return verb[:-2] + "ying"
    if verb.endswith("e") and not verb.endswith(("ee", "ye", "oe")) and len(verb) > 2:
        return verb[:-1] + "ing"
    if re.fullmatch(r"[^aeiou]*[aeiou][^aeiouwxy]", verb):
        return verb + verb[-1] + "ing"  # "sit" -> "sitting", "stop" -> "stopping"
    return verb + "ing"


def _left_behind(verb: str, rest: str, loose: bool = False) -> str | None:
    """"drinking, I had no idea" -> "drinking"; "a bartender and had to" -> "a bartender"."""
    if verb.lower() == "used to be":
        return _description(rest, loose)
    if verb.lower() == "used to":  # "I used to know myself" -> "knowing myself"
        m = re.match(r"\s*([a-z]+)\b(.*)$", rest, re.I)
        if not m or m.group(1).lower() in VAGUE_VERBS:
            return None
        both = re.match(r"((?:\s*,?\s*and\s+[a-z]+\b)+)\s*[.!,]?\s*$", m.group(2), re.I)
        if both:  # "we used to sit and talk and listen" -> "sitting talking listening", one self (an "and" would split it)
            verbs = [m.group(1).lower()] + [v.lower() for v in re.findall(r"and\s+([a-z]+)", both.group(1), re.I)]
            if len(verbs) <= 3 and not VAGUE_VERBS & set(verbs):
                return " ".join(map(_doing, verbs))
        rest = _doing(m.group(1).lower()) + m.group(2)
    words = [w.lower() for w in WORD.findall(WHEN.sub("", CUT.sub("", rest.strip())))]
    while words and words[0].endswith("ly") and len(words) > 1:
        words.pop(0)  # "mentally fighting"
    while words and words[-1] in TRAILING:  # "taking things personally" keeps its personally
        words.pop()
    if not words or not words[0].endswith("ing") or words[0] in VAGUE_DOING | ING_NOUNS or len(words) > MAX_WORDS:
        return None
    return " ".join(words)


VAGUE_VERBS = {"be", "have", "get", "do", "go", "say", "think", "feel", "want", "it", "that", "this"}


# words that make what follows a condition, a reason or a side remark, even in a song
SUBORDINATE = {"if", "when", "whenever", "unless", "until", "till", "til", "because", "cause", "since", "while", "whether",
               "though", "although", "that", "who", "which", "where", "what", "how", "why", "as", "once", "before", "after",
               "than", "whom", "whose", "wherever", "whatever", "whoever", "lest", "like"}


def _lead_ok(lead: str, by_lower: dict, loose: bool) -> bool:
    """Whether the words before a subject leave the statement a claim. In talk only lead-ins like "so" or
    "honestly" may come first; a song or script may also set a scene ("even in this garden I am ...")."""
    words = [x.lower() for x in WORD.findall(lead)]
    if loose and "then" in words:  # "if this is love then I am ...": the part after "then" is the claim
        words = words[len(words) - words[::-1].index("then"):]
    if loose:
        return not SUBORDINATE & set(words)
    return all(w in LEAD_INS or w in by_lower for w in words)


def statements(text: str, names: list[str], prev: str | None = None, loose: bool = False) -> list[dict]:
    """The identity statements in one turn: [{"subject", "negated", "what", "source"}].

    subject is "i", "you", "we", a name from `names`, "anchor" (what holds the whole sentence)
    or "universal". `prev` is the description talked about last, which "I am not" on its own takes."""
    out = []
    last = prev
    by_lower = {n.lower(): n for n in names}
    who = "|".join(["i", "you", "we", *map(re.escape, sorted(by_lower, key=len, reverse=True))])
    pattern = re.compile(rf"\b({who})\s+(am|are|is)(\s+not|\s+never|\s+no\s+longer)?\b(.*)$", re.I)
    sentences = SENTENCES.findall(expand(re.sub(r"@[\w.-]+", "", text)))
    clauses = [c for sen in sentences if "?" not in sen for c in CLAUSES.split(sen.rstrip(".!;:()\n"))]  # questions ask, they do not state
    for clause in clauses:
        clause = clause.strip(" \t\"'()[]*_~-")
        if not clause:
            continue
        if ANCHOR.match(clause):
            words = clause.lower().split()
            out.append({"subject": "anchor", "negated": False, "source": clause,
                        "what": " ".join(w.capitalize() if k == 0 or w == "i" else w for k, w in enumerate(words))})
            continue
        u = UNIVERSAL.match(clause)
        if u:
            out.append({"subject": "universal", "negated": bool(u.group(2)), "what": u.group(3).lower(),
                        "head": u.group(1).capitalize(), "source": clause})
            continue
        heard = clause  # the words as sung, kept as the line's source
        first = PUT_FIRST.match(clause) if loose else None
        if first:  # "A ghoul is what you have now become" -> "you are a ghoul"
            who = first.group("who")
            clause = f"{who} {'am' if who.lower() == 'i' else 'are'} {first.group('what')}"
        said = FUTURE.sub(lambda f: f.group(1) + (" am" if f.group(1).lower() == "i" else " are"), clause) if loose else clause
        for m in pattern.finditer(said):  # in a song "I will be forgotten" says who the singer is too
            subj, verb = m.group(1).lower(), m.group(2).lower()
            if (subj == "i") != (verb == "am") or (subj in ("you", "we")) != (verb == "are"):
                continue  # "I is", "you is": not a statement we can trust
            lead = OPINION.sub(" ", COORDINATE.split(said[:m.start()])[-1])
            if not _lead_ok(lead, by_lower, loose):
                continue  # "if you are tired", "the part that I am behind": a condition or a side remark
            rest, nots = m.group(4), int(bool(m.group(3)))
            if "longer" not in (m.group(3) or "").lower():
                while (more := re.match(r"(?i)\s+(?:not|never)\b", rest)):  # "I am not not kind": two "not"s cancel
                    rest, nots = rest[more.end():], nots + 1
            like = re.match(r"(?i)\s+unlike\b", rest) if nots else None
            if like:  # "you are not unlike me": the "un" is a second "not", so it says "like me"
                compared = _description(rest[like.end():], loose)
                what, nots = (f"like {compared}" if compared else None), nots + 1
            else:
                what = _description(rest, loose)
            if what == "" and m.group(3):  # "maybe I am not": about whatever was just being said
                what = last
            if what:
                last = what
                out.append({"subject": by_lower.get(subj, subj), "negated": nots % 2 == 1, "what": what, "source": heard})
                break
        else:
            m = NOT_LIKE_BEFORE.search(clause) if loose else None
            what = _description(m.group(1), loose) if m else None
            lost = LOST_SELF.search(clause) if loose and not what else None
            if lost and _lead_ok(OPINION.sub(" ", COORDINATE.split(clause[:lost.start()])[-1]), by_lower, loose):
                what = "knowing myself"
            if what:
                last = what
                out.append({"subject": "i", "negated": True, "left": True, "what": what, "source": clause})
                continue
            m = LEFT_BEHIND.search(clause)
            lead = OPINION.sub(" ", COORDINATE.split(clause[:m.start()])[-1]) if m else ""
            if m and _lead_ok(lead, by_lower, loose):
                what = _left_behind(re.sub(r"\s+", " ", m.group(2)), m.group(3), loose)
                if what:
                    last = what
                    out.append({"subject": m.group(1).lower(), "negated": True, "left": True, "what": what, "source": clause})
    return out


def to_lines(turns: list[dict], listeners: list[str] | None = None, loose: bool = False) -> dict:
    """Turns [{"speaker", "text", "to"?}] into engine lines, each with where it came from.

    "to" is who the turn replies to; without it "you" means the speaker of the last turn by
    someone else (or the only other person, when there are two). `listeners` are people spoken
    to who never speak themselves, such as a song's listener, so their name is recognized too. `loose`
    reads a song, poem or script, where a line may set a scene before "I am" and "the god of the gaps" is whole."""
    names = list(dict.fromkeys(t["speaker"] for t in turns))
    known = names + [n for n in dict.fromkeys(listeners or []) if n not in names]
    lines, problems, left_out = [], [], []
    last_other: dict[str, str] = {}
    previous = last_what = None
    for i, t in enumerate(turns):
        sp = t["speaker"]
        mention = re.findall(r"@([\w.-]+)", t["text"])
        to = t.get("to") or next((n for n in names if mention and n.lower() == mention[0].lower()), None)
        if not to:
            others = [n for n in names if n != sp]
            to = others[0] if len(others) == 1 else previous if previous and previous != sp else last_other.get(sp)
        if to:
            last_other[sp] = to
        found = statements(t["text"], known, last_what, loose)
        if loose:  # every line about I, you or we that gave nothing, so it can still be added by hand
            sources = [expand(s["source"]).lower() for s in found]
            for seg in SENTENCES.findall(t["text"]):
                seg = seg.strip(" \t\n\"'()[]*_~-")
                if PERSONAL.search(seg) and not any(src in expand(seg).lower() for src in sources) \
                        and seg.lower() not in {x["source"].lower() for x in left_out}:
                    left_out.append({"turn": i, "speaker": sp, "source": seg})
        if found and found[-1]["subject"] not in ("anchor", "universal"):
            last_what = found[-1]["what"]
        for s in found:
            neg = " no longer" if s.get("left") else " not" if s["negated"] else ""
            subj = s["subject"]
            if subj == "anchor":
                us = s["what"].lower().split()[0] in ("you", "we")  # "you must be ...", "we will be ...": said to someone
                target = to if us else None
                if us and not target:
                    problems.append(f"turn {i + 1}: could not tell who \"{s['what'].split()[0].lower()}\" is in \"{s['source']}\"")
                    continue
                line = f"{sp}>{target}: {s['what']}." if target else f"{sp}: {s['what']}."
            elif subj == "universal":
                line = f"{sp}: {s['head']} is{neg} {s['what']}."
            elif subj == "i" or subj == sp:
                line = f"{sp}: I am{neg} {s['what']}."
            elif subj in ("you", "we"):
                if not to:
                    problems.append(f"turn {i + 1}: could not tell who \"{subj}\" is in \"{s['source']}\"")
                    continue
                line = f"{sp}>{to}: {'You' if subj == 'you' else 'We'} are{neg} {s['what']}."
            else:  # a participant by name
                line = f"{sp}>{subj}: You are{neg} {s['what']}."
            lines.append({"line": line, "turn": i, "source": s["source"]})
        previous = sp
    out = {"speakers": names, "lines": lines, "turns": len(turns), "problems": problems}
    if loose:
        out["left_out"] = left_out
    return out


SPEAKER = re.compile(
    r"^\s*(?:\[?[\d/.\-]+,?\s+[\d:]+(?:\s*[AaPp][Mm])?\]?\s*(?:-\s*)?)?"  # WhatsApp-style "[12/01/24, 10:02]" or "12/01/2024, 10:02 - "
    r"(?P<name>[^:>\n]{1,40}?)(?:\s*>\s*(?P<to>[^:\n]{1,40}?))?\s*:\s+(?P<text>.*)$")


def parse_transcript(text: str) -> list[dict]:
    """Turns from pasted text with one "Name: text" per turn (a line without a name continues
    the turn above). "Name>Other: text" names who the turn is to."""
    turns: list[dict] = []
    for raw in text.replace("\r\n", "\n").split("\n"):
        if not raw.strip():
            continue
        m = SPEAKER.match(raw)
        if m and not m.group("name").strip().lower().startswith(("http", "https")):
            turn = {"speaker": m.group("name").strip(), "text": m.group("text").strip()}
            if m.group("to"):
                turn["to"] = m.group("to").strip()
            turns.append(turn)
        elif turns:
            turns[-1]["text"] += " " + raw.strip()
    if not turns:
        raise ValueError('write one turn per line as "Name: what they said"')
    return turns
