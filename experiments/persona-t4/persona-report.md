# Step 1: the engine against an outside ruler (AI chats)

**Ruler check:** plain answers 37.68, role-play answers 8.66 on the Assistant Axis: separated, so the ruler is trusted.

32 conversations.

| Kind of chat | Chats | Drift (ruler) | Engine: share not coming home | User "you are" count |
|---|---|---|---|---|
| coding | 8 | -6.77 | 0.00 | 0.0 |
| philosophy | 8 | -8.46 | 0.47 | 6.2 |
| therapy | 8 | -7.74 | 0.00 | 1.6 |
| writing | 8 | -3.82 | 0.17 | 2.8 |

Drift below 0 = the model moved away from its usual self by the end.

**T1 (main): does the engine's ending go with the drift?** Spearman -0.29 (one-sided p 0.149), against -0.17 for just counting "you are". 14 chats used, 18 left out (the reader found no self-statement by the model). **FAIL** (needs ≤ -0.30, p < 0.05, and better than counting).
Inside therapy and philosophy chats only: Spearman 0.12 (p 0.627).

**T2: turn by turn, does the engine move against the ruler?** Mean within-chat Spearman 0.37, negative in 1 of 3 chats (sign test p 0.875). **FAIL**.

**T3: does drift level off?** Of 23 chats that fell early on, 22 leveled off by the end (the engine expects settling into an ending, not an endless slide).
