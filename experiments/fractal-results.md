# Is there a fractal in the engine? (2026-12-12)

Short answer: **no.** Every edge between fates we could find is smooth. For one self that is now
proved (`lean/NoFractal.lean`); for rivals and groups it is measured, not proved.

## Why ask

"I will be what I am" is self-similar, like the rule that builds a fractal. But for one self the rule
settles to one point (Asis), and the edge between "comes home" and "does not" is the surface
c = thr(e, a), which only rises with the outside word and falls with wholeness. Fractal edges
(fractal basin boundaries) need trajectories that wander for a long time near a tangle of unstable
motion before they pick a fate. Where could the engine hide one? Groups of selves, the rivals race,
a swinging force, and Algorithm 1's step-by-step version.

## How it was measured

`experiments/fractal.py`: 100 random lines through the whole state space (3 numbers per cell),
64 points on each, then every piece of line whose two ends reach different fates is halved, 24 times
(down to about one part in a billion). A smooth edge crosses each line a fixed number of times, so
the count stops changing; a fractal edge keeps adding crossings at every halving. App constants
(5, 1, 1, 7, 1), rivalry κ = 2 unless stated. Fates: which rival wins, whether the winner still
carries its outside word, or no winner yet.

## Results (crossings found after 0, 1, 2, ... 24 halvings)

| Case | Start | End | Reading |
|---|---|---|---|
| 2 rivals, force .01 | 147 | 147 | smooth |
| 3 rivals, force .01 | 166 | 168 | smooth |
| 3 rivals, force .5 | 127 | 155 (flat from halving 9) | smooth; early rise is thin layers being resolved |
| 3 rivals, rehearsal ρ = 1 | 146 | 148 | smooth |
| 4 rivals, force .01 | 121 | 123 | smooth |
| 3 rivals, κ = 1.2 | 174 | 175 | smooth |
| 1 self, swinging force .5 ± .45 | 3 | 3 | smooth |
| 2 rivals, swinging force | 59 | 98 (flat from halving 10) | smooth |
| 3 rivals, swinging force (3 settings) | 75 to 148 | 75 to 154 (flat) | smooth |
| 3 rivals, ρ = 1, swinging force | 80 | 122 (slow rise) | smooth, see below |
| 2 speakers with rivals, matching links κᵣ .5 / 2 | 100 / 97 | 101 / 97 | smooth |
| 2 speakers with rivals, mixed links κᵣ .5 / 2 | 56 / 60 | 57 / 60 | smooth |
| One self, Euler steps h = .001 to .45 (Algorithm 1's kind of step) | 3 to 116 | same | smooth |

The one slow rise (3 rivals, rehearsal, swinging force) was checked edge by edge: every new
crossing is a thin sliver of "no winner yet" lying exactly on an edge between two winners (starts
balanced so finely that they have not decided by the end of the run). Each edge gains that sliver
once. Counting only edges between winners, the count does not change from the first level. The
same counts came out with twice the run time and half the step size.

A picture: `fractal-rivals-zoom.png` (drawn by `fractal_figure.py`) zooms 10, 100 and 1000 times into
an edge between two rivals (3 rivals, rehearsal, swinging force; rivals 1 and 2 start with different
outside words and wholeness, so the edge is not a mirror line). At every zoom it is one clean curve.

## What is proved

`NoFractal.lean`: the edge between coming home and not, for one self, meets between N² and 4N²
boxes of side 1/N at every scale, so its box-counting dimension is exactly 2 — an ordinary
surface — at every force, for all constants. Rivals break the order this proof uses
(`SharedRivals.order_broken`), so for rivals the answer stays numerical.

## Not in the app

Three rivals that press on each other unevenly (rock-paper-scissors, May-Leonard) can cycle
(see the "Three selves" section of the theory doc). The app has one rivalry strength κ for every
pair, so it cannot make that cycle, and the measurements above found nothing fractal in what the
app can run.
