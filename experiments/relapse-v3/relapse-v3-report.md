# Step 2, third try: reader v3 against relapse (r/stopdrinking badges)

Pre-registered in PREREG.md. Each test must hold in both stretches of time.

## 2019-2020

897 people with a known outcome, 538 reset their badge. Reader v3 heard the sober self for 798 of them (480 reset).

- Yardstick, sober days alone: AUC 0.72
- **T1** risk (distance below the home threshold): AUC 0.51, p 0.247 **FAIL** (needs >= 0.55, p < 0.05)
- **T2** craving words AUC 0.52, reader v3 tally AUC 0.53 **FAIL** (risk must beat both)
- **T3** inside sober-day quartiles: AUC 0.49, p 0.625 **FAIL**
- No pass mark: sober self comes home for 67% of those who reset vs 70% of those who kept; one time unit per post instead of per day: AUC 0.52

## 2021

598 people with a known outcome, 589 reset their badge. Reader v3 heard the sober self for 539 of them (531 reset).

- Yardstick, sober days alone: AUC 0.12
- **T1** risk (distance below the home threshold): AUC 0.47, p 0.589 **FAIL** (needs >= 0.55, p < 0.05)
- **T2** craving words AUC 0.59, reader v3 tally AUC 0.42 **FAIL** (risk must beat both)
- **T3** inside sober-day quartiles: AUC 0.50, p 0.502 **FAIL**
- No pass mark: sober self comes home for 70% of those who reset vs 62% of those who kept; one time unit per post instead of per day: AUC 0.45

## Verdict

**FAIL.** Reader v3 does not say who resets their badge.

AUC 0.5 = a coin, 1.0 = perfect. Relapse is read from the badge only, never from the words.
## Notes added after the run (2026-12-15, not part of the pre-registered output)

- **The 2021 ruler did not work.** 589 of 598 people "reset". Sober days predicted the opposite way (AUC 0.12), and the median anchor badge was 278 days for those who reset against 39 for the 9 who kept. In the 2021 archive a later post often carries a lower badge than the anchor even with no reset (probably stale or re-captured flair). So the 2021 stretch cannot score any reader, and its rows are left out of any claim.
- **The verdict comes from 2019-2020 alone, where the ruler works (sober days AUC 0.72), and it is a FAIL.** Reader v3 heard the sober self for 798 of 897 people (the old reader managed 479). Even so, its risk scored AUC 0.51. Its own tally scored 0.53 and craving words 0.52. PREREG.md says a T1 fail in either stretch is a fail, with no more tuning on these posts.
- With this ruler, no reading of a person's own words in the 60 days before the anchor beat chance by much. That holds for the engine, the tally and the word count alike. All the signal is in the badge itself.
