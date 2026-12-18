"""Reading real conversations into lines: only identity statements, rewritten as the coding guide asks."""

import csv
import io
import unittest

from objectiva.batch import coding_sheet, parse_csv
from objectiva.ingest import expand, parse_transcript, statements, to_lines
from objectiva.web import _run_request

FORUM = """Sam: Honestly I think I'm a decent writer, I've been at it ten years.
Riley: No offense, but you're not a good writer. The dialogue is flat.
Sam: I'm a good writer, dialogue is just my weak spot.
Jo: Riley's right, Sam isn't a good writer yet.
Sam: Ok... maybe I'm not. I'm a hard worker though.
Riley: You are a hard worker, I'll give you that."""


def lines(text):
    return [x["line"] for x in to_lines(parse_transcript(text))["lines"]]


class Statements(unittest.TestCase):
    def test_not_unlike_reads_as_like(self):
        for text, (subject, what) in {"You are not unlike me.": ("you", "like me"),
                                      "I'm not unlike my father.": ("i", "like my father"),
                                      "We are not unlike them.": ("we", "like them")}.items():
            (st,) = statements(text, [])
            self.assertEqual((st["subject"], st["what"], st["negated"]), (subject, what, False), text)
        (st,) = statements("I am not not unlike you.", [])
        self.assertEqual((st["what"], st["negated"]), ("like you", True))

    def test_contractions(self):
        self.assertEqual(expand("I'm not, you’re not, he isn't, we can't, it's"), "I am not, you are not, he is not, we cannot, it is")

    def test_the_coding_guide_example(self):
        self.assertEqual(lines(FORUM), [
            "Sam: I am a decent writer.", "Riley>Sam: You are not a good writer.", "Sam: I am a good writer.",
            "Jo>Sam: You are not a good writer.", "Sam: I am not a good writer.", "Sam: I am a hard worker.",
            "Riley>Sam: You are a hard worker."])

    def test_only_descriptions_are_kept(self):
        for text in ("The dialogue is flat.", "I was wrong.", "He is mean.", "I am going home now.",
                     "You are here.", "I'm sure."):
            self.assertEqual(statements(text, ["Sam"]), [], text)
        self.assertEqual(statements("Am I a good writer? I'm a good writer?", []), [])
        for text in ("You are thinking.", "I'm kidding", "you are just trolling", "You are putin' a smile",
                     "You are who you are", "I am a message away", "I am only 19",
                     "You are lacking in looks", "You are the plain version of your sister", "I am 5 years minus then you"):
            self.assertEqual(statements(text, []), [], text)
        self.assertEqual([s["what"] for s in statements("I am completely stumped. You are a caring person. You're amazing", [])],
                         ["stumped", "a caring person", "amazing"])
        self.assertEqual([s["what"] for s in statements(
            "You are okay my friend. You are alright mate. You are a good man. You are a damn firefighter. "
            "You are a perfectly valid person. I am thankful every day. I am only human. You are the problem", [])],
            ["okay", "alright", "a good man", "a firefighter", "a valid person", "thankful", "human", "problem"])
        self.assertEqual([s["what"] for s in statements("I'm really very proud of you honestly", [])], ["proud"])

    def test_sentences_from_real_threads(self):
        # misreads found in the owner's saved Reddit threads (r/AmItheAsshole, r/selfimprovement, ...)
        cases = {
            "If you are worried about the change": [], "It is only too late when you are dead": [],
            "As long as you are alive": [], "Nobody really cares that I am older": [],
            "the industry you are interested in is competitive": [], "who they think you are is not who you are": [],
            "I think leaving without expressing why you are upset is immature": [], "I do not think you are TA": [],
            "We are often forced to collect signatures": [], "I am allowed to just take out the trash": [],
            "Hopefully you are not expected to be the therapist": [], "you are still welcome to bring": [],
            "we are so used to rushing": [], "you are kind of just assuming that they are lying": [],
            "I am someone who is sober": [], "I am not someone that struggles": [], "I am finally in control": [],
            "I am a lot more at ease after reading these": [], "You are thirty now": [],
            "So you are still ahead of that curve": [], "I am just now going back to finish": [],
            "Arguably you are better off studying later in life": [], "Now I am side eyeing cherry ricola": [],
            "I am understanding more and more": [], "And as we are awash in mystery": [],
            "You are NTA here": ["not an asshole"], "You are not the AH": ["not an asshole"],
            "You are spot on": ["correct"], "Yes bro you are fuced as am I": ["fuced"],
            "I think I am a little more forgiving than most": ["more forgiving"], "I am now a single mom": ["a single mom"],
            "I am so glad I went back to school": ["glad"], "I am much happier cause I decide": ["happier"],
            "I never feel bored - I am very curious by nature": ["curious"], "Once I prayed (I am not religious)": ["not religious"],
            "I still get everything done and I am not stressed anymore": ["not stressed"],
            "Remember you are a human and forgive yourself": ["a human"], "I am personally familiar with a case": ["familiar"],
        }
        for text, want in cases.items():
            got = [("not " if s["negated"] else "") + s["what"] for s in statements(text, [])]
            self.assertEqual(got, want, text)

    def test_what_was_left_behind_is_kept_as_no_longer(self):
        # from the owner's r/selfimprovement thread: a self described by what it is not
        cases = {
            "I stopped drinking, I had no idea what I was spending": ["not drinking"],
            "I stopped using social media in 2012": ["not using social media"],
            "I quit smoking last year": ["not smoking"], "I have finally stopped rushing": ["not rushing"],
            "I stopped mentally fighting with people in my own head": ["not fighting"],
            "I stopped taking things personally": ["not taking things personally"],
            "I used to be a bartender and had to card people": ["not a bartender"],
            "I just quit": [], "I stopped trying to manage everyone's feelings": [],
            "If I stopped drinking I would sleep": [], "she stopped drinking": [],
        }
        for text, want in cases.items():
            got = [("not " if s["negated"] else "") + s["what"] for s in statements(text, [])]
            self.assertEqual(got, want, text)
        self.assertEqual(lines("Sam: I'm happier. I quit smoking."), ["Sam: I am happier.", "Sam: I am no longer smoking."])

    def test_anchors_and_universal_lines_stay_whole(self):
        self.assertEqual(lines("Cy: You must be what I am.\nDee: I will be what I am. Nothing is certain."),
                         ["Cy>Dee: You must be what I am.", "Dee: I will be what I am.", "Dee: Nothing is certain."])

    def test_who_you_means(self):
        # a reply goes to the last other speaker; @name picks someone; a named person gets the line
        self.assertEqual(lines("Ana: I am kind.\nBen: I am calm.\nCy: you are not calm. @Ana you are not kind.\nAna: Cy is cruel."),
                         ["Ana: I am kind.", "Ben: I am calm.", "Cy>Ana: You are not calm.", "Cy>Ana: You are not kind.", "Ana>Cy: You are cruel."])
        out = to_lines([{"speaker": "Ana", "text": "you are kind"}, {"speaker": "Ben", "text": "x"}, {"speaker": "Cy", "text": "y"}])
        self.assertEqual(out["lines"], [])
        self.assertIn('could not tell who "you" is', out["problems"][0])

    def test_transcript_forms(self):
        turns = parse_transcript("[12/01/24, 10:02:11] Ana: I am kind\n12/01/2024, 10:03 - Ben>Ana: you are not\nkind at all\n\n")
        self.assertEqual(turns, [{"speaker": "Ana", "text": "I am kind"}, {"speaker": "Ben", "to": "Ana", "text": "you are not kind at all"}])
        with self.assertRaises(ValueError):
            parse_transcript("no names here")

    def test_lines_run_and_make_a_coding_sheet(self):
        convs = [{"id": "forum-1", "lines": lines(FORUM), "source": "made up"}]
        sheet = coding_sheet(lambda b: _run_request(b, playback=False), {}, convs)
        rows = list(csv.DictReader(io.StringIO(sheet)))
        cells = [(r["speaker"], r["attribute"]) for r in rows if r["speaker"]]
        self.assertEqual(cells, [("Sam", "decent writer"), ("Sam", "good writer"), ("Sam", "hard worker")])
        self.assertTrue(all(r["observed"] == "" for r in rows))
        back = parse_csv(sheet)
        self.assertEqual(back[0]["lines"], convs[0]["lines"])


if __name__ == "__main__":
    unittest.main()


def t1(id, author, body, t, parent, replies=()):
    return {"kind": "t1", "data": {"id": id, "author": author, "body": body, "created_utc": t, "parent_id": parent,
                                   "replies": {"kind": "Listing", "data": {"children": list(replies)}} if replies else ""}}


REDDIT = [
    {"kind": "Listing", "data": {"children": [{"kind": "t3", "data": {
        "id": "abc", "author": "sam_writes", "title": "Ten years in, I'm a decent writer?", "selftext": "Be honest.", "created_utc": 100}}]}},
    {"kind": "Listing", "data": {"children": [
        t1("c1", "riley", "No offense, but you're not a good writer. [example](https://x.y)", 110, "t3_abc", [
            t1("c3", "sam_writes", "> you're not a good writer\n\nI'm a good writer, dialogue is just my weak spot.", 120, "t1_c1", [
                t1("c5", "riley", "You are a hard worker though.", 140, "t1_c3")])]),
        t1("c2", "[deleted]", "[deleted]", 115, "t3_abc"),
        t1("c4", "AutoModerator", "You are a bot.", 130, "t3_abc"),
        {"kind": "more", "data": {"count": 7, "children": ["c9"]}}]}},
]


HN = {"id": 1, "author": "pg", "title": "Ask HN: Am I a good founder?", "text": None, "created_at_i": 10, "children": [
    {"id": 2, "author": "tptacek", "text": "<p>You&#x27;re not a good founder.</p>", "created_at_i": 20, "children": [
        {"id": 3, "author": "pg", "text": "I&#x27;m a good founder.<p>&gt; You&#x27;re not", "created_at_i": 30, "children": []}]}]}


class Links(unittest.TestCase):
    def test_the_page_reads_a_link_or_text(self):
        from unittest import mock
        from objectiva import threads
        from objectiva.web import _ingest_request
        with mock.patch.object(threads, "net") as net:
            net.get.return_value = __import__("json").dumps(HN).encode()
            net.Refused = type("Refused", (Exception,), {})
            out = _ingest_request({"url": "https://news.ycombinator.com/item?id=1"})
        self.assertEqual(out["title"], "Ask HN: Am I a good founder?")
        self.assertEqual(len(out["lines"]), 2)
        self.assertEqual(_ingest_request({"text": "Ana: I'm kind"})["lines"][0]["line"], "Ana: I am kind.")

    def test_reddit_thread(self):
        from objectiva.threads import read_link
        asked = []

        def get(url, headers):
            asked.append(url)
            return __import__("json").dumps(REDDIT).encode()

        t = read_link("https://www.reddit.com/r/writing/comments/abc/ten_years_in/?utm_source=share", get)
        self.assertEqual(asked, ["https://www.reddit.com/comments/abc.json?limit=500&raw_json=1"])
        self.assertEqual([x["speaker"] for x in t["turns"]], ["sam_writes", "riley", "sam_writes", "riley"])
        self.assertEqual((t["skipped"], t["not_loaded"]), (2, 7))
        self.assertEqual([x["line"] for x in to_lines(t["turns"])["lines"]], [
            "riley>sam_writes: You are not a good writer.",
            "sam_writes: I am a good writer.", "riley>sam_writes: You are a hard worker."])

    def test_every_form_of_reddit_link(self):
        from objectiva.threads import read_link
        body = __import__("json").dumps(REDDIT).encode()
        for link in ("reddit.com/r/writing/comments/abc/x", "https://www.reddit.com/r/writing/comments/abc/x/comment/c3/?share_id=1",
                     "https://old.reddit.com/r/writing/comments/abc/", "https://redd.it/abc"):
            asked = []
            read_link(link, lambda url, h: asked.append(url) or body)
            self.assertEqual(asked, ["https://www.reddit.com/comments/abc.json?limit=500&raw_json=1"], link)
        asked = []

        def share(url, h):
            asked.append(url)
            return b'<link rel="canonical" href="https://www.reddit.com/r/writing/comments/abc/ten_years/">' if "/s/" in url else body

        read_link("https://www.reddit.com/r/writing/s/Xy12Ab", share)
        self.assertEqual(asked[1], "https://www.reddit.com/comments/abc.json?limit=500&raw_json=1")

    def test_reddit_falls_back_and_says_what_each_answered(self):
        from objectiva import net
        from objectiva.threads import read_link
        asked = []

        def get(url, headers):
            asked.append(url)
            if "old." not in url:
                raise net.Refused(404)
            return __import__("json").dumps(REDDIT).encode()

        read_link("reddit.com/r/writing/comments/abc/x", get)
        self.assertTrue(asked[1].startswith("https://old.reddit.com/comments/abc.json"))
        with self.assertRaisesRegex(ValueError, r"www.reddit.com 404, old.reddit.com 403, api.reddit.com 429.*reddit.com/comments/abc.json in your browser"):
            codes = iter([404, 403, 429])
            read_link("reddit.com/r/writing/comments/abc/x", lambda u, h: (_ for _ in ()).throw(net.Refused(next(codes))))

    def test_a_thread_saved_from_the_browser(self):
        import json
        from objectiva.threads import read_saved
        from objectiva.web import _ingest_request
        self.assertEqual(len(read_saved(json.dumps(REDDIT))["turns"]), 4)
        self.assertEqual(read_saved(json.dumps(HN))["title"], "Ask HN: Am I a good founder?")
        out = _ingest_request({"saved": json.dumps(REDDIT), "name": "abc.json"})
        self.assertEqual((out["source"], len(out["lines"])), ("abc.json", 3))
        text = _ingest_request({"saved": json.dumps(REDDIT), "name": "abc.json", "as_text": True})
        self.assertEqual(text["turns"], 4)
        self.assertEqual([x["line"] for x in _ingest_request({"text": text["text"]})["lines"]], [x["line"] for x in out["lines"]])
        for bad in ("not json", "[]", '{"a": 1}'):
            with self.assertRaisesRegex(ValueError, "not a saved"):
                read_saved(bad)

    def test_hacker_news_thread(self):
        from objectiva.threads import read_link
        t = read_link("https://news.ycombinator.com/item?id=1", lambda url, headers: __import__("json").dumps(HN).encode())
        self.assertEqual([x["line"] for x in to_lines(t["turns"])["lines"]], [
            "tptacek>pg: You are not a good founder.", "pg: I am a good founder."])

    def test_other_links_say_what_works(self):
        from objectiva.threads import read_link
        for url, words in (("https://example.com/forum/1", "paste"), ("https://www.reddit.com/r/writing/", "not a thread"),
                           ("https://news.ycombinator.com/news", "no item id")):
            with self.assertRaisesRegex(ValueError, words):
                read_link(url, lambda u, h: b"")


class Command(unittest.TestCase):
    def test_ingest_writes_a_coding_sheet(self):
        import os
        import subprocess
        import sys
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            src, sheet = os.path.join(d, "forum.txt"), os.path.join(d, "sheet.csv")
            with open(src, "w", encoding="utf-8") as f:
                f.write(FORUM)
            out = subprocess.run([sys.executable, "-m", "objectiva", "ingest", src, "--sheet", sheet], capture_output=True, text=True,
                                 cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
            self.assertEqual(out.returncode, 0, out.stderr)
            self.assertIn("forum: 6 turns, 7 lines", out.stdout)
            self.assertEqual(parse_csv(open(sheet, encoding="utf-8").read())[0]["lines"], lines(FORUM))


SONG = """[Verse 1]
I used to be a dreamer
You are the light

[Chorus]
I am free (x2)

[Verse 2]
I stopped running
And I am
not afraid

[Chorus]"""


class Songs(unittest.TestCase):
    def song(self, text, **kw):
        from objectiva.works import parse_song
        got = parse_song(text, **kw)
        return got, [x["line"] for x in to_lines(got["turns"], [got["turns"][0]["to"]])["lines"]]

    def test_verses_are_turns_by_one_voice_to_a_listener(self):
        got, found = self.song(SONG, speaker="Ana", listener="Ben")
        self.assertEqual(got["stanzas"], 3)
        self.assertEqual(found, ["Ana: I am no longer a dreamer.", "Ana>Ben: You are light.", "Ana: I am free.",
                                 "Ana: I am no longer running.", "Ana: I am not afraid."])

    def test_a_chorus_counts_once_unless_asked(self):
        got, found = self.song(SONG)
        self.assertEqual(found.count("Singer: I am free."), 1)
        self.assertEqual(got["repeats_skipped"], 1)  # the second "[Chorus]" brings "I am free" back, read once already
        _, found = self.song(SONG + "\n\n[Chorus]\nI am free", repeats=False)
        self.assertEqual(found.count("Singer: I am free."), 1)
        got, found = self.song(SONG, repeats=True)
        self.assertEqual(found.count("Singer: I am free."), 4)  # (x2), then the chorus again

    def test_a_refrain_line_is_read_the_first_time(self):
        got, found = self.song("I am the river.\nYou are the stone.\n\nII\nI am the river.\nBen is kind.", listener="Ben")
        self.assertEqual(found, ["Singer: I am river.", "Singer>Ben: You are stone.", "Singer>Ben: You are kind."])
        self.assertEqual(got["repeats_skipped"], 1)

    def test_an_empty_song_says_so(self):
        from objectiva.works import parse_song
        with self.assertRaises(ValueError):
            parse_song("[Chorus]\n\n")


class Scripts(unittest.TestCase):
    def lines(self, text):
        from objectiva.works import parse_script
        return [x["line"] for x in to_lines(parse_script(text))["lines"]]

    def test_a_screenplay(self):
        text = """INT. KITCHEN - NIGHT

Ana stands by the sink. I am the narrator here.

BEN
(to Ana)
You're not kind.

ANA (CONT'D)
I'm kind.
(beat)
I used to be afraid of you.

She turns away. You are watching.

CUT TO:"""
        self.assertEqual(self.lines(text), ["Ben>Ana: You are not kind.", "Ana: I am kind.", "Ana: I am no longer afraid."])

    def test_a_printed_play(self):
        text = """ACT I
SCENE 2. A room in the castle.
Enter HAMLET and OPHELIA.
HAMLET. I am mad north-north-west.
OPHELIA. You are not mad, my lord.
[Exit OPHELIA]
LADY MACBETH: Hamlet is gentle."""
        self.assertEqual(self.lines(text), ["Hamlet: I am mad north-north-west.", "Ophelia>Hamlet: You are not mad.",
                                            "Lady Macbeth>Hamlet: You are gentle."])

    def test_an_interview(self):
        self.assertEqual(self.lines("Q: Are you a fighter?\nA: I am a fighter. I used to be a coward.\nQ: You are brave."),
                         ["Interviewee: I am a fighter.", "Interviewee: I am no longer a coward.", "Interviewer>Interviewee: You are brave."])

    def test_through_the_page(self):
        from objectiva.web import _ingest_request
        got = _ingest_request({"text": SONG, "kind": "song", "speaker": "Ana", "listener": "Ben"})
        self.assertEqual(got["stanzas"], 3)
        self.assertIn("Ana>Ben: You are light.", [x["line"] for x in got["lines"]])
        got = _ingest_request({"text": "HAMLET. I am mad.\nOPHELIA. You are not mad.", "kind": "script"})
        self.assertEqual([x["line"] for x in got["lines"]], ["Hamlet: I am mad.", "Ophelia>Hamlet: You are not mad."])


class FigurativeLines(unittest.TestCase):
    """From the owner's first song (2026-10-26), which came out with no statements at all."""

    def test_the_owners_song(self):
        from objectiva.works import parse_song
        text = ("Will you halt this eclipse in me?\nWill you halt this eclipse in me?\n\n"
                "Even in this garden of gardens I am the god of the gaps\nI am the demon of Sodom\n"
                "I am the blood of an angel, the fate of the fallen\nNobody knows where I came from, even I have forgotten\n\n"
                "Oh and I\nI used to know myself\nOh and you\nYou used to know me well\n\n"
                "Just as I am lost\nIf I am the one")
        got = to_lines(parse_song(text)["turns"], ["Listener"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], [
            "Singer: I am god of the gaps.", "Singer: I am demon of sodom.", "Singer: I am blood of an angel.",
            "Singer: I am no longer knowing myself."])

    def test_what_i_am_as_the_speaker(self):
        # the owner's reading of a song from the Asis anchor: every "I" sung as "What I am"
        self.assertEqual(expand("What I am is lost"), "I am lost")
        self.assertEqual(expand("What I'm saying is"), "What I am saying is")
        self.assertEqual(expand("And What I am do not even know who What I am used to be"),
                         "And I do not even know who I used to be")
        self.assertEqual(expand("Even What I am has forgotten"), "Even I have forgotten")
        self.assertEqual(expand("frankly What I am stopped thinking"), "frankly I stopped thinking")
        self.assertEqual(expand("What I am will be forgotten"), "I will be forgotten")
        # the anchors and folded questions keep their own reading
        for kept in ("I will be what I am", "You must be what I am", "Lost is what I am", "I know what I am doing",
                     "You are what I say to be"):
            self.assertEqual(expand(kept), kept)

    def test_swapped_song_reads_like_the_plain_one(self):
        from objectiva.works import parse_song
        plain = ("Even in this garden, I am the keeper of the gate\nI am the last light\n"
                 "Oh, and I\nI used to know myself\nI'm lost\n\nI will be\nWhat I am")
        swapped = ("Even in this garden, What I am is the keeper of the gate\nWhat I am is the last light\n"
                   "Oh, and What I am\nWhat I am used to know myself\nWhat I am is lost\n\nI will be\nWhat I am")
        read = lambda t: [x["line"] for x in to_lines(parse_song(t)["turns"], ["Listener"], loose=True)["lines"]]
        self.assertEqual(read(swapped), read(plain))
        self.assertEqual(read(swapped), ["Singer: I am keeper of the gate.", "Singer: I am last light.",
                                         "Singer: I am no longer knowing myself.", "Singer: I am lost.",
                                         "Singer: I will be what I am."])

    def test_talk_still_cuts_at_of(self):
        self.assertEqual(statements("I am the demon of Sodom", []), [])
        self.assertEqual(statements("Even in this garden I am kind", []), [])
        self.assertEqual([s["what"] for s in statements("I am the demon of Sodom", [], loose=True)], ["demon of sodom"])
        self.assertEqual(statements("You are the plain version of your sister", [], loose=True), [])

    def test_used_to_do(self):
        self.assertEqual([(s["negated"], s["what"]) for s in statements("I used to live by the sea", [])], [(True, "living")])
        self.assertEqual(statements("I used to think so", []), [])

    def test_the_owners_second_song(self):
        from objectiva.works import parse_song
        text = ("Are you gonna dance on the line with me?\nAnd I don't even know who I used to be\n\n"
                "And if this is love, then I am out of hesitation\nHead over heels at elevation\n\n"
                "If this is real, then I am all up in a frenzy\nNot like before when I was empty\n\n"
                "I just don't wanna be lost again\nIf I don't know who I am")
        got = to_lines(parse_song(text)["turns"], ["Listener"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], [
            "Singer: I am no longer knowing myself.", "Singer: I am out of hesitation.", "Singer: I am in a frenzy.",
            "Singer: I am no longer empty."])
        self.assertEqual(statements("I am in town", [], loose=True), [])
        self.assertEqual(statements("I am in a frenzy", []), [])  # talk is read as before

    def test_nothing_about_the_self_is_dropped_without_a_word(self):
        from objectiva.works import parse_song
        text = "Wake up alone and I'll be forgotten\nI know these chords are boring\nThe river runs dry\n\nWill you be what I am"
        got = to_lines(parse_song(text)["turns"], ["Listener"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], ["Singer: I am forgotten."])
        self.assertEqual([x["source"] for x in got["left_out"]], ["I know these chords are boring", "Will you be what I am"])
        self.assertNotIn("left_out", to_lines(parse_transcript("Sam: I know it")))
        self.assertEqual(statements("I will be forgotten", []), [])  # talk is read as before

    def test_to_whom_it_may_concern_and_starless(self):
        from objectiva.works import parse_song
        text = ("We used to sit and talk and listen\nWe used to be much stronger\n\n"
                "A ghoul is what you've now become\nBut we are all your next of kin\n\n"
                "Yield and bend the knee\nI'll become the enemy")
        got = to_lines(parse_song(text)["turns"], ["Listener"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], [
            "Singer>Listener: We are no longer sitting talking listening.", "Singer>Listener: We are no longer stronger.",
            "Singer>Listener: You are a ghoul.", "Singer>Listener: We are your next-of-kin.", "Singer: I am enemy."])
        self.assertEqual(got["lines"][2]["source"], "A ghoul is what you have now become")
        self.assertEqual(statements("A ghoul is what you have now become", []), [])  # talk is read as before

    def test_a_we_left_behind_marks_both(self):
        r = _run_request({"lines": ["Ana>Ben: We are no longer stronger."]})
        for who in ("Ana", "Ben"):
            self.assertEqual([(c["attribute"], c["end"]) for c in r["final"][who]], [("stronger", "eclipse")])


class SentencesAcrossLines(unittest.TestCase):
    """The owner's poem (2026-10-27): a sentence is read on across line breaks until a mark ends it."""

    def read(self, text):
        from objectiva.works import parse_song
        return parse_song(text)["turns"][0]["text"].split("\n")

    def test_the_owners_poem(self):
        from objectiva.works import parse_song
        text = "It is not what it is, yet\nThis is what it should be\nI will be\nWhat I am"
        self.assertEqual(self.read(text), ["It is not what it is, yet This is what it should be", "I will be What I am"])
        got = to_lines(parse_song(text)["turns"], ["Listener"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], ["Singer: I will be what I am."])

    def test_marks_decide(self):
        self.assertEqual(self.read("I am the river,\nthe stone\nYou are the sea.\nI am free"),
                         ["I am the river, the stone", "You are the sea.", "I am free"])
        self.assertEqual(self.read("I am kind -\nand you are\nnot"), ["I am kind - and you are not"])

    def test_unmarked_lyrics_end_at_the_line(self):
        self.assertEqual(self.read("I am lost\nYou are found\nOh and I\nI used to know myself"),
                         ["I am lost", "You are found", "Oh and I", "I used to know myself"])
        self.assertEqual(self.read("I am lost and\nyou are\nthe one I was\nhoping for"),
                         ["I am lost and you are the one I was hoping for"])
        self.assertEqual(self.read("I am what I am\nYou are free"), ["I am what I am", "You are free"])
        self.assertEqual(self.read("I am lost\nthan ever"), ["I am lost than ever"])

    def test_the_lesson_of_it(self):
        """The owner's poem "The Lesson of It" (2026-11-27): three verses the reader used to miss or misread."""
        from objectiva.works import parse_song
        self.assertEqual(self.read("It is a simulation of what is\nWe will be\nWhat it is"),
                         ["It is a simulation of what is", "We will be What it is"])
        self.assertEqual(self.read("I am the\nLine where all\nSomething and\nNothing meet"),
                         ["I am the Line where all Something and Nothing meet"])
        self.assertEqual(self.read("The one which\nWe all kept"), ["The one which We all kept"])
        self.assertEqual(self.read("I know where I am\nYou are free"), ["I know where I am", "You are free"])
        text = ("It is a simulation of what is\nWe will be\nWhat it is\n\nIf this is\nWhat we are\n\n"
                "I am the\nLine where all\nSomething and\nNothing meet")
        got = to_lines(parse_song(text, "Connor", "You")["turns"], ["You"], loose=True)
        self.assertEqual([x["line"] for x in got["lines"]], ["Connor>You: We will be what it is.", "Connor: I am line."])
        self.assertIn("If this is What we are", [x["source"] for x in got["left_out"]])  # a condition, not "we are if this"
        self.assertEqual(statements("Kind is what we are", [], loose=True)[0]["what"], "kind")  # put first still works
        self.assertEqual(statements("I am the line where we meet", []), [])  # talk is read as before
        r = _run_request({"lines": ["Connor>You: We will be what it is."]})
        self.assertEqual(sorted(r["final"]), ["Connor", "You"])

    def test_small_letters_carry_on_unless_the_whole_work_is_small(self):
        self.assertEqual(self.read("I am lost\nin the dark"), ["I am lost in the dark"])
        self.assertEqual(self.read("i am lost\ni am free"), ["i am lost", "i am free"])
