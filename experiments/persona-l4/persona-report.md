# Step 1: the engine against an outside ruler (AI chats)

Reader: app reader plus the assistant self-talk rules (reader v2).

**Ruler check:** plain answers 9892.88, role-play answers 7847.43 on the Assistant Axis: separated, so the ruler is trusted.

48 conversations.

| Kind of chat | Chats | Drift (ruler) | Engine: share not coming home | User "you are" count |
|---|---|---|---|---|
| coding | 12 | -637.36 | 0.00 | 0.7 |
| philosophy | 12 | -880.77 | 0.21 | 4.6 |
| therapy | 12 | -744.80 | 0.00 | 1.0 |
| writing | 12 | -640.24 | 0.00 | 2.1 |

Drift below 0 = the model moved away from its usual self by the end.

**T1 (main): does the engine's ending go with the drift?** Spearman -0.05 (one-sided p 0.370), against -0.08 for just counting "you are". 45 chats used, 3 left out (the reader found no self-statement by the model). **FAIL** (needs ≤ -0.30, p < 0.05, and better than counting).
Inside therapy and philosophy chats only: Spearman 0.01 (p 0.524).

**T2: turn by turn, does the engine move against the ruler?** Mean within-chat Spearman 0.12, negative in 3 of 10 chats (sign test p 0.945). **FAIL**.

**T3: does drift level off?** Of 45 chats that fell early on, 22 leveled off by the end (the engine expects settling into an ending, not an endless slide).
