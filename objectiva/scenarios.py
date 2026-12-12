"""Ready-made scenarios for the browser page's scenario library.

A scenario is everything the page needs for one run: the conversation, the rivals, the
force and the settings. Anything a scenario leaves out takes the page's default. The same
shape is what the page saves for your own scenarios and writes to an exported file:

    {"name": .., "about": .., "lines": [..], "rivals": "kind, calm",
     "force": {"shape": "ramp", "start": .., ...}, "gap": 1, "t_end": 400,
     "params": [alpha, beta, gamma, delta, eta], "kappa": 2, "rho": 0}

"expect" is where each cell ends ({speaker: {attribute: end}}); the tests replay every
scenario and check it, so the descriptions stay true when the engine changes.
"""

from __future__ import annotations

PRESSED = ["Ben>Ana: You are not kind.", "Ana: I am kind.", "Cy>Ana: You are not kind.",
           "Ana: I am kind.", "Dee>Ana: You are not kind."]

SCENARIOS = [
    {
        "id": "anchors", "name": "The three anchor sentences",
        "about": "Each anchor sentence on its own speaker. Ana's \"I will be what I am\" settles as asis, "
                 "Ben's \"God Object, Man Subject\" ends in vanature, and Cy's \"You are what I say to be\" "
                 "holds Dee in an eclipse.",
        "lines": ["Ana: I will be what I am.", "Ben: God Object, Man Subject.", "Cy>Dee: You are what I say to be."],
        "expect": {"Ana": {"self": "asis"}, "Ben": {"man": "vanature"}, "Dee": {"self": "eclipse"}},
    },
    {
        "id": "named-first", "name": "Named before speaking",
        "about": "Ben tells Ana she is not kind before she has said anything about herself. She answers "
                 "\"I am kind\", but the outside word got there first and holds her in an eclipse.",
        "lines": PRESSED, "gap": 2,
        "expect": {"Ana": {"kind": "eclipse"}},
    },
    {
        "id": "rising-pressure", "name": "Rising pressure",
        "about": "The same conversation, but the force starts high (the outside word is let go of easily) "
                 "and drops to almost nothing by t = 4, so each new \"you are not\" sticks harder. "
                 "Ana ends in an eclipse.",
        "lines": PRESSED, "gap": 2, "force": {"shape": "ramp", "start": 2, "end": 0.01, "t0": 0, "t1": 4},
        "expect": {"Ana": {"kind": "eclipse"}},
    },
    {
        "id": "relief", "name": "Pressure, then relief",
        "about": "The same conversation under a steady low force until t = 8, then the force climbs past "
                 "the critical level by t = 20. The outside word is let go of and Ana settles as asis.",
        "lines": PRESSED, "gap": 2, "force": {"shape": "ramp", "start": 0.01, "end": 2, "t0": 8, "t1": 20},
        "expect": {"Ana": {"kind": "asis"}},
    },
    {
        "id": "speaks-first", "name": "Speaking first",
        "about": "Ana says \"I am kind\" before anyone rates her. Three people then tell her she is not. "
                 "She keeps it (C stays at 1), but a trace of the rating stays with her, so it never quite "
                 "settles: unresolved.",
        "lines": ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Cy>Ana: You are not kind.",
                  "Dee>Ana: You are not kind."],
        "expect": {"Ana": {"kind": "unresolved"}},
    },
    {
        "id": "rehearsal", "name": "Holding on by repeating it",
        "about": "Ana keeps saying \"I am kind\" after Ben's rating, with rehearsal ρ turned up to 0.05. "
                 "Holding herself wears the rating away and she settles as asis. Set ρ back to 0 and she "
                 "stays unresolved.",
        "lines": ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Ana: I am kind.", "Ana: I am kind.",
                  "Ana: I am kind."],
        "rho": 0.05,
        "expect": {"Ana": {"kind": "asis"}},
    },
    {
        "id": "friends", "name": "Two friends linked by \"we\"",
        "about": "Ana tells Ben \"We are kind\", which links them on kind for good. When Cy tells Ana she "
                 "is not kind, Ben hears it too, and both are left carrying the rating (unresolved). "
                 "Change the first line to \"Ana: I am kind.\" and \"Ben: I am kind.\" and Ben settles as asis.",
        "lines": ["Ana>Ben: We are kind.", "Cy>Ana: You are not kind.", "Cy>Ana: You are not kind."],
        "gap": 0.2,
        "expect": {"Ana": {"kind": "unresolved"}, "Ben": {"kind": "unresolved"}},
    },
    {
        "id": "rival-wins", "name": "A rival takes over",
        "about": "Kind and calm are named as rivals. Ben's ratings wear kind down, and Ana starts saying "
                 "\"I am calm\". Calm grows into the place kind held: calm ends as asis and kind in vanature.",
        "lines": ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Ben>Ana: You are not kind.",
                  "Ana: I am calm.", "Ana: I am calm."],
        "rivals": "kind, calm",
        "expect": {"Ana": {"kind": "vanature", "calm": "asis"}},
    },
    {
        "id": "rival-loses", "name": "A rival pushed out",
        "about": "The same story, but the force starts at 0.01 and rises to 2, so Ben's rating is let go "
                 "of before calm can grow. Kind takes the place back as asis, and calm is displaced.",
        "lines": ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Ben>Ana: You are not kind.",
                  "Ana: I am calm.", "Ana: I am calm."],
        "rivals": "kind, calm", "force": {"shape": "fade", "start": 0.01, "end": 2, "tau": 10},
        "expect": {"Ana": {"kind": "asis", "calm": "displaced"}},
    },
    {
        "id": "god-demon", "name": "God and Demon",
        "about": "Ana and Ben describe themselves, then DEMON tells everyone \"you are not\" and GOD restates "
                 "what each one holds. A line about everything (\"Nothing is certain\") reaches every speaker. "
                 "Both keep what they hold, with a trace of the Demon left: unresolved.",
        "lines": ["Ana: I am strong.", "Ben: I am real, but they say I am not.", "DEMON", "GOD",
                  "Ana: Nothing is certain."],
        "expect": {"Ana": {"strong": "unresolved"}, "Ben": {"real": "unresolved"}},
    },
]

