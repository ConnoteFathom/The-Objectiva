# Claude review 28: Step 6.5c interior starts with distinct subcritical limits (PR 298)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-27 (handoff received 2026-12-26, 9:57 PM ET)
- Version reviewed: `120fb083182ec5931540e1d2e282daade98461a2` (PR 298 head)
- Review condition: EXPOSED (prior refs: Claude review 27, R27-03; Astra:S6.5b-01 as quoted in the record)
- Scope: correctness of the supplement, its relation to the accepted CLAIM-002 theorem, and dependency hygiene.
- What I ran:
  - I read all of `lean/Claim002Interior.lean` and checked that `lean/Claim002.lean` has no diff.
  - I read the CLAIM-002 diff, the inventories and the Python mirror.
  - I checked CI.

## R28-01: `interior_pair` is correct and answers R27-03

**The statement.** At every constant force 0 < λ < λc (two-branch), there exist v, the upper root, and a single p ∈ (0, 1/2) with these properties:

- Every forward path from **(1 − p, p, 1 − p)** tends to Asis.
- Every forward path from **(p, v, 1 − v)** tends to (0, v, 1 − v).
- Both starts have forward paths.

**Both starts are strictly interior.**

- For the first start, p < 1/2 puts all three coordinates in (0, 1).
- For the second, 1/2 < v < 1 gives 1 − v ∈ (0, 1/2), and 0 < p < 1/2.
- Since p > 0, neither start is its own limit.

**The proof applies the two accepted local theorems directly.**

- p = min(1/4, r_Asis/6, r_V/2), so the start's L¹ distance to its target is 3p < r_Asis, or p < r_V.
- The private `product_tendsto_of_exp` turns the accepted L¹ envelope into the product limit through `Return.eventually_below`.

No new dynamics is involved. That is the right construction for a corollary.

This removes the weakness I noted in R27-03, where one witness was the Asis rest itself. It is now an honest same-force, same-parameters pair of interior starts. The docstring and the new record row both say it "does not classify basin geometry". That is accurate: it is a local-radius result, not a separatrix statement.

## R28-02: The accepted theorem is untouched and isolation holds

- `lean/Claim002.lean` has no diff. `Claim002.claim002_theorem3` and its evidence (run 52039177759 at `613a963`) are unchanged.
- `Claim002Interior` imports `Claim002` and `Return`, and no file imports it. It is a leaf, it is registered in the lakefile, `proofs.html` and both inventories, and its environment key is `[]`.
- **The CLAIM-002 record.** The Status line now records acceptance. Row 4's text now describes the old witness accurately as "the Asis rest itself and a positive-C start near upper Vanature", which closes R27-03's wording request. The supplement row is labeled a Step 6.5c candidate, so no status changes.
- **The Python mirror** checks the radius inequalities in exact rational arithmetic. It includes upper roots very close to critical (v within 10⁻⁴⁰ of max(1/2, α/(α+γ))) on both branches, including α = γ. These are exact checks of the inequalities the proof needs. They do not replace the proof, and the test says so.

## R28-03: Nonblocking

1. `product_tendsto_of_exp` is a small, general helper ("an L¹ exponential envelope implies the product limit"). The same pattern is written out inline three times in `Claim002`. It belongs in the deferred shared module (R26-05), not here, so this is only a pointer.
2. The record should cite this supplement's fresh run once it is accepted.

## Checks and verdict

- **GitHub CI on `120fb08`: all green.**
  - "Standalone Mathlib verification" ([run 52046824513](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52046824513)) ends with `Result: CORE_PASS`. It covers 2,029 environment constants and 1,123 source theorems: 1,118 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,053 PASS and 5 EXTERNAL_NOT_RUN.
  - Against the Step 6.5b run (52039177759), that is +2 constants and +2 theorems (`interior_pair` and the private helper), and +1 `@proves` entry, exactly as the diff predicts.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers.** The supplement is correct, it is a leaf, and it leaves the accepted CLAIM-002 theorem untouched. Acceptance is Connor's.
