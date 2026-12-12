# Prediction 4 on people's writing (people-fades.csv, 1 engine unit = 1.0 days)

Posts 681,009 by 19,316 writers; 137,472 posts hold 209,613 identity statements; 2,114 (writer, word) pairs have a fade after an "I am"; 2,220 fades in all.

Engine verdict at the fade: 94% come home (margin > 0). Kinds: not 2,192, left 28.

## Came back within 30 days (fades followed by at least 30 days of writing: 1,376)

| Engine state right after the fade | Fades | Came back | Median days to come back |
| --- | --- | --- | --- |
| below the threshold (engine: does not come home) | 92 | 26% | 4 |
| just above (margin 0-0.1) | 0 | – | – |
| margin 0.1-0.3 | 0 | – | – |
| margin 0.3-0.6 | 386 | 11% | 7 |
| far above (margin over 0.6) | 898 | 26% | 8 |

Which fades come back: the engine's margin scores 0.577 (0.5 = no better than chance; shuffled within strata 0.569, p = 0.3043). A plain count of "I am" minus "not" before the fade scores 0.664.
Engine says home: 22% came back; engine says not home: 26% (shuffle p = 0.8731).

Prediction 4 (slower near the tipping point): among 277 fades the engine sends home that came back, margin vs days to come back: Spearman +0.131 (predicted negative; shuffle p = 0.9615). Engine time to come home vs days: -0.124 (predicted positive).

Prediction 7 ("no longer" stays gone): "no longer" fades came back 11% of 18; plain "not" 22% of 1,358 (shuffle p = 0.2579).

## Came back within 90 days (fades followed by at least 90 days of writing: 854)

| Engine state right after the fade | Fades | Came back | Median days to come back |
| --- | --- | --- | --- |
| below the threshold (engine: does not come home) | 64 | 34% | 16 |
| just above (margin 0-0.1) | 0 | – | – |
| margin 0.1-0.3 | 0 | – | – |
| margin 0.3-0.6 | 209 | 16% | 11 |
| far above (margin over 0.6) | 581 | 42% | 21 |

Which fades come back: the engine's margin scores 0.588 (0.5 = no better than chance; shuffled within strata 0.565, p = 0.0740). A plain count of "I am" minus "not" before the fade scores 0.671.
Engine says home: 35% came back; engine says not home: 34% (shuffle p = 0.5217).

Prediction 4 (slower near the tipping point): among 276 fades the engine sends home that came back, margin vs days to come back: Spearman +0.056 (predicted negative; shuffle p = 0.9440). Engine time to come home vs days: -0.035 (predicted positive).

Prediction 7 ("no longer" stays gone): "no longer" fades came back 31% of 13; plain "not" 35% of 841 (shuffle p = 0.5212).

## Slowing before a loss

Words a writer let fade and come back at least three times: 13. Trend of the days to come back over successive fades (Kendall tau, positive = getting slower): before a final loss +nan (n = 0); no final loss +0.341 (n = 11).

## Most common faded words

| Word | Fades | Came back (any time) | Engine says home |
| --- | --- | --- | --- |
| happy | 228 | 58% | 95% |
| afraid | 101 | 45% | 93% |
| tired | 101 | 63% | 96% |
| ready | 91 | 38% | 90% |
| good | 76 | 24% | 83% |
| excited | 71 | 66% | 100% |
| worried | 61 | 36% | 90% |
| proud | 52 | 46% | 96% |
| sick | 49 | 55% | 100% |
| mad | 47 | 30% | 81% |
| glad | 36 | 61% | 100% |
| scared | 35 | 34% | 97% |
| surprised | 34 | 47% | 94% |
| interested | 33 | 30% | 85% |
| angry | 32 | 41% | 81% |

