import unittest

from objectiva.ingest import parse_transcript
from objectiva.paths import word_paths
from objectiva.works import parse_song


def lands(text):
    return [(r["word"], r["lands"], r["rule"]) for r in word_paths(parse_transcript(text))["refs"]]


class PathsTest(unittest.TestCase):
    def test_people(self):
        got = lands("Ana>Ben: I think you are kind.\nBen: We are fine. Cy said she was here.\nCy: He is lazy.")
        self.assertEqual(got[0], ("I", "Ana", "self"))
        self.assertEqual(got[1], ("you", "Ben", "you"))
        self.assertEqual(got[2], ("We", "Ben and everyone here", "group-all"))
        self.assertEqual(got[3], ("she", "Cy", "person"))
        self.assertEqual(got[4], ("He", "Ana", "person"))

    def test_you_without_to_is_the_last_other_speaker(self):
        self.assertIn(("You", "Ben", "you-last"), lands("Ben: Hello.\nAna: You are late."))
        self.assertIn(("you", "whoever is listening", "you-none"), lands("Ana: I miss you."))

    def test_things(self):
        self.assertIn(("That's", "kind", "thing"), lands("Ben: Kind? That's me."))
        self.assertIn(("it", "afraid", "thing"), lands("Ana: I was afraid. I got over it."))
        self.assertIn(("It", "music", "thing"), lands("Ana: I love music. It saves me."))
        self.assertIn(("It", "job", "thing"), lands("Ana: I lost my job last week. It hurts."))
        self.assertIn(("that", "dress", "forward"), lands("Ana: I love that dress."))
        self.assertIn(("that", "man", "back"), lands("Ana: He is the man that left."))
        self.assertIn(("that", None, "join"), lands("Ana: I think that you are lazy."))
        self.assertIn(("it", None, "thing-none"), lands("Ana: Is it over?"))

    def test_that_at_the_end_of_a_sentence(self):
        self.assertIn(("that", "music", "thing"), lands("Ana: I love music. I love that"))
        self.assertIn(("That", None, "thing-none"), lands("Ana: That."))
        self.assertIn(("that", "kind", "thing"), lands("Ana: I am kind. Is it that? Yes."))

    def test_targets_name_the_places_a_word_lands(self):
        m = word_paths(parse_transcript("Ben: Kind? That's me.\nAna: I was afraid. I got over it.\nCy: She left."))
        refs = {r["id"]: r for r in m["refs"]}
        self.assertEqual(refs["w1.1"]["targets"], ["w1.0"])  # That's -> Kind
        self.assertEqual(refs["w1.2"]["targets"], ["s1"])    # me -> Ben, the speaker of turn 1
        self.assertEqual(refs["w2.6"]["targets"], ["w2.2"])  # it -> afraid
        self.assertEqual(refs["w3.0"]["targets"], ["s1"])    # She -> Ben (Ana is the one Cy answers)
        self.assertEqual([t["k"] for t in m["turns"][0]["tokens"]], ["kind", "that", "me"])
        self.assertEqual(m["turns"][1]["key"], "ana")

    def test_what_operators_make_three_paths(self):
        m = word_paths(parse_transcript("Ana: What I think is that you are kind. What if we left?\n"
                                        "Ben>Ana: I know what you do. What they say is wrong. What is it?\nAna: What I feel is real."))
        ops = {r["phrase"]: r for r in m["refs"] if r.get("phrase")}
        self.assertEqual(sorted(ops), ["What I feel", "What I think", "What if we left", "What they say", "what you do"])
        self.assertEqual(ops["What I think"]["kind"], "subjective")
        self.assertEqual(ops["What I think"]["targets"], ["s1"])
        self.assertEqual(ops["What I think"]["path"], [ops["What I think"]["id"], ops["What I feel"]["id"]])
        self.assertEqual(ops["what you do"]["kind"], "objective")
        self.assertEqual(ops["what you do"]["lands"], "Ana")
        self.assertEqual(ops["What they say"]["path"], [ops["what you do"]["id"], ops["What they say"]["id"]])
        self.assertEqual(ops["What if we left"]["kind"], "shared")
        self.assertEqual(ops["What if we left"]["words"], ["w1.8", "w1.9", "w1.10", "w1.11"])

    def test_word_directory(self):
        m = word_paths(parse_transcript("Ana: I am kind.\nBen: I am kind too."))
        w = {e["word"]: e for e in m["words"]}
        self.assertEqual(w["kind"]["count"], 2)
        self.assertEqual(w["kind"]["speakers"], ["Ana", "Ben"])
        self.assertEqual(w["i"]["axiom"], "candature")
        self.assertEqual(w["i"]["lands"], {"Ana": 1, "Ben": 1})
        self.assertEqual(w["kind"]["turns"], [1, 2])

    def test_song_you_is_the_listener(self):
        song = parse_song("I am lost\nand you are gone", "Maynard", "Her")
        self.assertIn(("you", "Her", "you"), [(r["word"], r["lands"], r["rule"]) for r in word_paths(song["turns"])["refs"]])


if __name__ == "__main__":
    unittest.main()
