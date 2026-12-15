# Pre-registration: reader v3 against relapse (2026-12-15)

Written and committed before any run of reader v3 on posts. The git commit date of this file is the
record. Nothing below may change after the first run; any later change is a new test with a new name.

## Why

Steps 1 and 2 of the outside-ruler test failed (persona drift rho -0.05; relapse AUC 0.50). The
proved math is not in question. The weak link is how words become states. Faults in the old reader,
found by looking at what it read (not at who relapsed): it hears only "I am X" (no reading for 418 of
897 people, about two self-words for the rest); every word is its own self, so the self at stake is
split up or missed; time is one unit per line and every self settles for 400 units, so nearly every
cell comes home (785 of 917 cells) and the reading is almost always 0.

## What changes (reader v3, `experiments/sober_reader.py`)

- One cell, the sober self. Every first-person saying about drinking is a record on it.
- Deeds, wants, stopping and leaving behind count, not only "I am": told true (I'm sober, I didn't
  drink, I quit drinking, I don't want to drink, I used to drink, IWNDWYT), told false (I drank,
  I relapsed, I want a drink, I can't stop drinking, I'm hungover, I'm not sober), left behind
  (I used to be sober, I'm no longer sober, I lost my sobriety). Questions, "if/when" clauses,
  drinks that are not alcohol and "I'm an alcoholic" give nothing. Two "not"s cancel.
- Real time: one unit = one day between posts, the app's constants (5, 1, 1, 7, 1), force 0.01,
  no rivals, no rehearsal, no settling.
- Reading at the anchor post: risk = thr(E, A) - C, the distance below the proved home threshold
  (lean/Threshold.lean). Positive means the sober self will not come home on its own.

The reader was written and checked only on made-up sentences (`tests/test_sober_reader.py`). The
posts were never opened in the cloud session that wrote it (they are in the owner's Google Drive).

## Data, people and ruler (unchanged from ruler v2)

r/stopdrinking submissions from the Arctic Shift archive. One episode per person: anchor = first badge
post with an earlier post of theirs within 60 days; words = their posts in the 60 days up to the anchor;
relapse = a later badge within 180 days shows fewer days; kept = a later badge 60+ days on within a week
of the expected count; everyone else is left out. People with no sober-self record are left out (counted).

Two stretches of time, analysed separately:
1. 2019-01 to 2020-12 (the stretch the old reader failed on; reader v3 has not seen it)
2. 2021-01 to 2021-12 (fresh: never read by any reader). If the archive has no 2021 files, 2017-01 to
   2018-12 is used instead, and the report says so.

## Tests (each must hold in BOTH stretches)

- **T1** risk predicts relapse: AUC >= 0.55 and one-sided permutation p < 0.05 (2,000 shuffles).
- **T2** risk beats (a) the craving-word count used before and (b) the tally of reader v3's own records
  (share of told-false records), so that the engine's dynamics add something to the reader.
- **T3** risk adds to the badge: mean AUC > 0.5 inside sober-day quartiles, stratified permutation p < 0.05.

## How results will be read (fixed now)

- T1, T2, T3 pass in both: reader v3 with the engine tracks relapse beyond the badge and beyond counting.
- T1 and T3 pass, T2 fails against the tally: the gain is in the reader; the dynamics add nothing here.
- T1 and T3 pass, T2 fails only against craving words: the engine tracks, but no better than a word count.
- T1 passes, T3 fails: the reading mostly repeats the badge.
- T1 fails in either stretch: reader v3 does not track relapse; no further tuning on these posts.

Reported with no pass mark: coverage, share whose sober self comes home in each group, risk with one
time unit per post instead of per day. No other readings, constants or windows will be tried on these
two stretches.
