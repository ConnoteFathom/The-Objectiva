"""The concept directory: every term the app uses, what it means and where it comes from.

Each entry gives the term, the owner's plain name when there is one, a group, its source
(the Lexomorphia glossary, The Exonegalysis, or a rule or choice the owner made), the
source's own words where it has them, a plain meaning, how the app uses it, an example,
the words that signal it (axioms only, taken from objectiva.lexicon) and related terms.

Glossary quotes are copied exactly from "Lexomorphia Objectiva" (the glossary PDF).
"""

from __future__ import annotations

from .lexicon import AXIOMS

GLOSSARY = "Lexomorphia glossary"
PAPER = "The Exonegalysis"
YOURS = "Your rule"
CHOICE = "Your choice"

GROUPS = ("The three ends", "Core terms", "Axioms", "Recursive tools", "Archetypes",
          "Applied constructs", "The paper's terms", "Your rules", "Extensions you chose")

_E = [
    # --- The three ends ---------------------------------------------------------------
    dict(id="asis", term="Asis", plain="Holds", group="The three ends", source=GLOSSARY,
         quote="A self-correcting coherence condition instantiated within a mortal embodied perspective, "
               "whereby that perspective expresses what it structurally is, remains relationally entangled "
               "with other expressions, and restores alignment when contradiction arises.",
         meaning="The self-description stays. The speaker's own word is the last word, others agreed, "
                 "or a kind word went unargued.",
         in_app="An end the engine predicts and a mark you can give. In the numbers: C = 1, E = 0. "
                "Its anchor sentence: “I will be what I am.”",
         example="Ana: I am kind. Ben: You are kind.", see=["vanature", "eclipse", "c-e-a"]),
    dict(id="vanature", term="Vanature", plain="Let go", group="The three ends", source=GLOSSARY,
         quote="The null-state; absence of recursive awareness or the unknowable void where perception ceases.",
         meaning="The self-description is handed on or dropped. The speaker claimed it and then said they are "
                 "not, or never claimed it and was only told they are not.",
         in_app="An end the engine predicts and a mark you can give. In the numbers: C = 0, and it never "
                "comes back. It is also one of the five axioms. Its anchor sentence: “God Object, Man Subject.”",
         example="Ana: I am kind. Ana: I am not kind.", see=["asis", "eclipse", "axiom-vanature"]),
    dict(id="eclipse", term="Eclipse", plain="Defined by what it is not", group="The three ends", source=GLOSSARY,
         quote="A linguistic wound left when perception defines itself by what it is not.",
         meaning="The self is carried through a loss or a “not”: what it left behind, or an outside "
                 "“you are not” or “you are what I say to be” that had the last say while the speaker stayed and never answered.",
         in_app="An end the engine predicts and a mark you can give. In the numbers: the outside word holds "
                "it down, E stays above C. Lines like “I used to be afraid” are read as “I am no longer afraid” "
                "and predicted here. Its anchor sentence: “You are what I say to be.”",
         example="Ana: I am thankful I finally got out.", see=["rule-eclipse", "rule-used-to", "asis", "vanature"]),
    dict(id="unresolved", term="Unresolved", plain="Undecided", group="The three ends", source=PAPER,
         meaning="Not settled yet: the cell is still in the balance between the ends.",
         in_app="Shown when a run stops before a cell reaches a region it cannot leave. During Play most "
                "cells show this until they settle. “I am X” followed by “I am no longer X” often stays here.",
         example="Ana: I am brave. Ana: I am no longer brave.", see=["algorithm-1"]),
    dict(id="displaced", term="Displaced", plain="Pushed out by a rival", group="The three ends", source=CHOICE,
         meaning="Another word you named as its rival took its place.",
         in_app="Only with words in the Rivals box (under Advanced). In the numbers: C = 0 and E = 0.",
         example="Rivals: kind, cruel", see=["rivals"]),

    # --- Core terms -------------------------------------------------------------------
    dict(id="lexomorphia-objectiva", term="Lexomorphia Objectiva", group="Core terms", source=GLOSSARY,
         quote="What refers to the objective structure of meaning that shapes perception, belief, identity, and "
               "behavior independent of any one individual’s intention and describes how this language, "
               "repetition, and these social reinforcement patterns will influence individuals long before they "
               "can become fully aware of it.",
         meaning="The framework as a whole: how words, said again and again by oneself and others, shape who "
                 "someone takes themselves to be.",
         in_app="The layer that reads speakers, their words and the room they are in (Lexomorphs and Baths) "
                "and hands each self-description to the Exonegalysis engine.",
         see=["lexomorph", "exonegalysis", "infinite-baths"]),
    dict(id="lexomorph", term="Lexomorph", group="Core terms", source=GLOSSARY,
         quote="A present being who survives by shaping and reshaping identity through any recursive linguistic "
               "pattern of its nature.",
         meaning="A speaker.",
         in_app="Each name before a colon (Ana:, Ben:) is one Lexomorph. It holds one cell per thing it says "
                "or is told it is, keeps everything it has said, and hears itself say it.",
         example="Ana: I am kind.  (Ana is the Lexomorph, kind is her cell)", see=["c-e-a", "infinite-baths"]),

    # --- Recursive tools --------------------------------------------------------------
    dict(id="knot-principle", term="Knot Principle", group="Recursive tools", source=GLOSSARY,
         quote="Any redefinition of negation as entanglement; 'not' becomes a recursive presence rather than "
               "absence, or a “Knot.”",
         meaning="Saying “not” does not erase a thing; it ties the “not” to it, so both are now there.",
         in_app="In the engine, a claim can be told true and told false at once (the knot verdict). "
                "Knot negation swaps the two records rather than deleting one. Motto: “We’re not”.",
         example="Ana: I am kind. Ben: You are not kind.  (kind is now both)", see=["verdicts", "withdrawal"]),
    dict(id="knot-of-knowing", term="Knot of Knowing", group="Recursive tools", source=GLOSSARY,
         quote="The compression of identity in recursive, layered constructions rather than any fixed entity.",
         meaning="Who someone is lives in the layers of what has been said, not in one fixed thing.",
         in_app="Why each speaker keeps a history and every cell is moved from where it already is, "
                "rather than reset by each new line. Motto: “That's it”.",
         see=["lexomorph", "knot-principle"]),
    dict(id="observer-fold", term="Observer Fold", group="Recursive tools", source=GLOSSARY,
         quote="The position or layer in man-made “time” from which one perceives and speaks from; can stack "
               "and shift dynamically through recursion.",
         meaning="The layer someone speaks from: “they say I am”, “I think you are”.",
         in_app="Counted as the number of reporting verbs (say, think, believe…) in front of a claim. It is "
                "a mark only and does not change the numbers. The claim is about the first person named after "
                "the last reporting verb. Motto: “When it does”.",
         example="Ana: They say I am lazy.  (one fold; about Ana)", see=["lexomorph"]),
    dict(id="infinite-baths", term="Infinite Baths", group="Recursive tools", source=GLOSSARY,
         quote="Symbolic spacetime; where multiple perceptual boundaries intersect, forming shared or "
               "conflicting realities.",
         meaning="The room where several speakers hear each other.",
         in_app="A Bath: every conversation, song or script is run as one. “I” goes to the speaker, “you” to "
                "the one addressed, “we” to both (and links them for good), and lines about everything "
                "(“nothing is certain”) to everyone. Motto: “Something”.",
         example="Ana>Ben: You are kind.", see=["lexomorph", "axiom-ambiture", "axiom-omniture"]),

    # --- Archetypes -------------------------------------------------------------------
    dict(id="god", term="God", group="Archetypes", source=GLOSSARY,
         quote="The unknowable placeholder for ultimate recursion or source; invoked when symbolic survival "
               "exceeds referent.",
         meaning="What keeps a self-description alive past what it first referred to.",
         in_app="A force acting on a Bath, never a speaker (your reading, 2026-10-25). A line GOD restates "
                "every self-description each speaker currently holds.",
         example="GOD", see=["demon"]),
    dict(id="demon", term="Demon", group="Archetypes", source=GLOSSARY,
         quote="A solitary entity beyond recursion, commerce, and submission; a cautionary or aspirational "
               "archetype.",
         meaning="The outside negating will, on its own and answerable to no one.",
         in_app="A force acting on a Bath, never a speaker. A line DEMON tells every speaker “you are not” "
                "about each thing they hold (“sustain and negate”, your choice 2026-10-25).",
         example="DEMON", see=["god", "exonegalysis"]),

    # --- Applied constructs -----------------------------------------------------------
    dict(id="exonegalysis", term="Exonegalysis", group="Applied constructs", source=GLOSSARY,
         quote="The process by which a structure, identity, or system is dissolved through an externally applied "
               "negating will.",
         meaning="Being undone by an outside “you are not”. It is also the name of the paper that turns "
                 "Lexomorphia into equations, which the engine runs.",
         in_app="The engine itself: every prediction comes from the paper's equations.",
         see=["c-e-a", "force", "demon"]),
    dict(id="self-unaware", term="Self-unaware", group="Applied constructs", source=GLOSSARY,
         quote="The remainder after certainty, control, and resolution all fail to finalize meaning but instead "
               "describe the emotional process of what can be perceived as \"I am not real.\"",
         meaning="Something held about a speaker with no self-rating behind it, only a standing outside one.",
         in_app="Listed for a speaker (on the command line) when a cell has an outside rating and no claim of "
                "the speaker's own.",
         example="Ben>Ana: You are not real.", see=["eclipse"]),

    # --- The paper's terms ------------------------------------------------------------
    dict(id="c-e-a", term="C, E and A", group="The paper's terms", source=PAPER,
         meaning="The three numbers in each cell. C: how much the speaker holds it true of itself (Candature). "
                 "E: how much an outside “you are not” holds against it (Exature). A: how well the self holds "
                 "together; “we” raises it.",
         in_app="Shown in the Table tab under Advanced. They move by the paper's three equations: "
                "dC = αAC(1−C) − γEC, dE = −βλE + δ(1−A)(1−E)E, dA = η[1 − (E−C)⁺ − A].",
         see=["constants", "force"]),
    dict(id="verdicts", term="Verdicts (told true, told false)", group="The paper's terms", source=PAPER,
         meaning="Each claim keeps two records: was it told true, was it told false. That gives four verdicts: "
                 "true, false, both (a knot) and neither.",
         in_app="Each line about a speaker adds to the told-true or told-false count of the cell it names; "
                "the counts set where C and E start.",
         see=["knot-principle", "withdrawal"]),
    dict(id="withdrawal", term="Withdrawal", group="The paper's terms", source=PAPER,
         meaning="Dropping the told-false record and keeping the told-true one: the outside “not” is let go.",
         in_app="What a large enough force λ does to an eclipse over time.", see=["force", "verdicts"]),
    dict(id="force", term="Force λ and the critical level λc", group="The paper's terms", source=PAPER,
         meaning="λ is how strongly the outside “you are not” is being let go. Small λ keeps it in force; large "
                 "λ lets it go. Above the critical level λc an eclipse cannot hold.",
         in_app="Set under Advanced (steady, ramp, fade, pulse, wave or steps). Default 0.01. Sweeps vary it.",
         see=["withdrawal", "constants"]),
    dict(id="constants", term="Constants α β γ δ η", group="The paper's terms", source=PAPER,
         meaning="How fast each part of the equations works. α: the self restoring itself. β: the force "
                 "wearing E down. γ: the outside word wearing C down. δ: E feeding on a self that does not hold "
                 "together. η: how fast A follows.",
         in_app="Defaults α=5 β=1 γ=1 δ=7 η=1. Calibration on a language model measured β≈27; the others keep "
                "their defaults.",
         see=["c-e-a", "force"]),
    dict(id="algorithm-1", term="Algorithm 1 (the certifier)", group="The paper's terms", source=PAPER,
         meaning="A way of running the equations that only gives an answer once it is certain: it keeps one "
                 "path below and one above the exact one, and reports an end only when both have entered a "
                 "region they cannot leave.",
         in_app="Used by the command line (py -m objectiva run, and text with each cell's certified end). If neither "
                "path has settled, the answer is Undecided.",
         see=["unresolved"]),

    # --- Your rules -------------------------------------------------------------------
    dict(id="rule-eclipse", term="What eclipse means here", plain="Defined by what it is not", group="Your rules",
         source=YOURS,
         meaning="Use the glossary's definition (self carried through a loss or a “not”), not just “an outside "
                 "word rules”. Kind words nobody answered are Holds, not eclipse.",
         in_app="The coding guide and the built-in marker follow it. Set 2026-10-26.",
         example="I am thankful I finally got out.", see=["eclipse", "rule-used-to"]),
    dict(id="rule-used-to", term="“I used to be X”", plain="Defined by what it is not", group="Your rules",
         source=YOURS,
         meaning="A self left behind is defined by what it is not. Also “not like before when I was X” and "
                 "“I don't know who I used to be”.",
         in_app="Read as “I am no longer X” and predicted as eclipse. A plain “I am not X” still means Let go. "
                "Set 2026-10-26.",
         example="I used to be afraid.  →  I am no longer afraid.", see=["eclipse", "rule-eclipse"]),
    dict(id="rule-native", term="Native only", group="Your rules", source=YOURS,
         meaning="The app works on its own, with no marks from any outside source but you.",
         in_app="No outside AI or online service reads, marks or explains anything. The marker, the reader and "
                "these directories are built-in rules. Set 2026-10-26.",
         see=["marker"]),
    dict(id="anchors", term="Anchor sentences", group="Your rules", source=YOURS,
         meaning="One sentence for each end, which must always land there.",
         in_app="“I will be what I am” → Holds. “God Object, Man Subject” → Let go. “You are what I say to be” → "
                "Defined by what it is not. Tests check all three.",
         see=["asis", "vanature", "eclipse"]),
    dict(id="marker", term="The marker", group="Your rules", source=YOURS,
         meaning="A second coder built from word rules, apart from the engine, that marks what really happened.",
         in_app="Mark for me and Mark every piece for me. Its marks are kept apart from yours and from blind "
                "tests, and cleared each time the app starts.",
         see=["rule-native"]),

    # --- Extensions you chose ----------------------------------------------------------
    dict(id="rivals", term="Rivals (κ)", group="Extensions you chose", source=CHOICE,
         meaning="Words you name as rivals compete for the same place in a speaker: as one grows, the others "
                 "shrink. Not in the paper.",
         in_app="The Rivals box under Advanced. Off when empty. Strength κ = 2, measured about 2.",
         example="kind, cruel", see=["displaced"]),
    dict(id="rehearsal", term="Rehearsal (ρ)", group="Extensions you chose", source=CHOICE,
         meaning="A self-description that holds itself steadily wears its outside rating down. Not in the paper.",
         in_app="Off by default (ρ = 0); measured about 0.01.", see=["c-e-a"]),
]

for _name, _ax in AXIOMS.items():
    _E.append(dict(
        id="axiom-" + _name, term=_name.capitalize(), group="Axioms", source=GLOSSARY,
        quote={"vanature": "The null-state; absence of recursive awareness or the unknowable void where perception ceases.",
               "omniture": "Total perceptual variability; the Infinite Baths of perceptual states accessible to being. "
                           "The source of what everything is and will be.",
               "candature": "Internal awareness or subjective cognition; perception as experienced from within.",
               "exature": "Externalized perception; the outward expression or rating of one’s awareness by others, or "
                          "simply anything that is described.",
               "ambiture": "The harmonizing force that balances Candature and Exature; the will to integrate inner and "
                           "outer perception in meaning."}[_name],
        meaning=f"One of the five minimum axioms of self-perception. Motto: “{_ax['gloss']}”.",
        in_app={"vanature": "A line in this voice holds the Subject's self at 0 (“God Object, Man Subject”).",
                "omniture": "A line about everything (“nothing is certain”) reaches every cell the speaker holds, "
                            "and in a Bath every speaker.",
                "candature": "“I am …” lines: they raise C, the speaker's own hold on the cell.",
                "exature": "“You are …” lines from someone else: they reach the cell as an outside word (E).",
                "ambiture": "“We are …” lines: they raise A and link the speakers for good on that word."}[_name],
        words=list(_ax["words"]),
        see=["c-e-a"] + (["vanature"] if _name == "vanature" else [])))

ENTRIES: list[dict] = sorted(_E, key=lambda e: (GROUPS.index(e["group"]), _E.index(e)))
BY_ID = {e["id"]: e for e in ENTRIES}


def find(query: str) -> list[dict]:
    """Entries whose term, plain name, words or text contain every word of the query."""
    words = query.lower().split()
    def text(e: dict) -> str:
        return " ".join(str(e.get(k, "")) for k in ("term", "plain", "quote", "meaning", "in_app", "example")).lower() \
            + " " + " ".join(e.get("words", ()))
    return [e for e in ENTRIES if all(w in text(e) for w in words)]
