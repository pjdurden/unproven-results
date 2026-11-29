# A one percent dark branching fixes the ratio of proton-emitting to dark neutron decays between 197/3 and 199

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-fixes-the-ratio-of-proton-emitt-try2.lean](073-a-one-percent-dark-branching-fixes-the-ratio-of-proton-emitt-try2.lean)

## Result
In every World satisfying the hypothesis, the total rate of neutron decays that emit a proton is more than 197/3 (about 65.7) times the dark decay rate and at most 199 times it:

(197/3) · Γ_dark < Γ_p ≤ 199 · Γ_dark.

The key step is an exact sum rule that holds in every World and does not use the hypothesis: Γ_total = Γ_p + Γ_dark. Baryon conservation, energy conservation and the fact that the proton is the only light visible baryon together mean that every open decay with no proton must contain a dark particle. So no rate can fall outside these two classes. The one percent window, pushed through this sum rule, gives the numerical band for the ratio. In the other direction, the band gives back the one percent window (`reverse`).

## How it follows from the hypothesis
1. `sum_nonpos_aux`, `sum_nonneg_aux`, `le_sum_aux`: facts about finite multisets. If every term is ≤ 0, the sum is ≤ 0. Nonnegative masses have a nonnegative sum. A single nonnegative mass is at most the total mass of the final state.
2. `partition_rate`: for every final state s, rate s equals the proton-indicator term plus the dark-indicator term. If the proton is in s, the decay is not a DarkDecay. If the proton is absent and rate s = 0, both terms are 0. If the proton is absent and rate s > 0, suppose s had no dark particle. Then `baryon_cons` gives total baryon number 1, so some particle i in s has positive baryon number. By step 1 and `energy_cons`, its mass is below the neutron mass. `light_baryon` then forces i = proton, which contradicts the proton being absent. So s is a DarkDecay.
3. `ind_summable`: each indicator series is summable, by comparison with the summable, nonnegative rate.
4. `total_eq`: summing step 2 over all final states gives Γ_total = Γ_p + Γ_dark.
5. `main`: Γ_total ≥ 0, and Γ_total = 0 would make the branching 0, which is below 1/200. So Γ_total > 0. Clearing denominators turns the hypothesis into Γ_total/200 ≤ Γ_dark < 3Γ_total/200. Substituting step 4 gives Γ_p ≤ 199 Γ_dark and 197 Γ_dark < 3 Γ_p.
6. `reverse`: the band forces Γ_dark > 0, so Γ_total > 0. Step 4 then turns the band back into 1/200 ≤ branching < 3/200.

## Why the hypothesis is needed
In the sample world with dark branching 1/1000, the dark rate is 1/1000 and the proton rate is 999/1000. That is far more than 199 times the dark rate, so Result fails. A small but nonzero dark branching is therefore not enough. The one percent figure is what puts the ratio in the band (and `reverse` shows the band in turn gives back the one percent figure).

```lean
/-- The total rate of proton-emitting neutron decays lies strictly above 197/3 times
the dark decay rate and at most 199 times it. -/
def Result (w : World) : Prop :=
  197 / 3 * w.darkRate < w.protonRate ∧ w.protonRate ≤ 199 * w.darkRate
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says: (197/3)·Γ_dark < Γ_p ≤ 199·Γ_dark. Doing the algebra with b = Γ_d/(Γ_p+Γ_d) confirms the bounds. b ≥ 1/200 is the same as Γ_p ≤ 199Γ_d, and b < 3/200 is the same as 197Γ_d < 3Γ_p. The English doesn't claim anything beyond that.
- **From wild: no.** The only real content is the sum rule Γ_total = Γ_p + Γ_dark. That comes from the modelling axioms alone (`baryon_cons`, `energy_cons`, `light_baryon`, and DarkDecay being defined as "dark particle present and no proton"). None of it uses the dark-decay hypothesis. With that rule in hand, Result is just the hypothesis rewritten. The `reverse` lemma proves they are equivalent. So the "1% window" goes in, and the same window comes out as a ratio of rates. This is a restatement, not a consequence that rests on the wild claim.
- **Physics.** This is the standard bookkeeping in Fornal and Grinstein: τ_beam = τ_n / Br(n→p+anything), with Br ≈ 99% and 1% going dark. Γ_p/Γ_dark ≈ 99 is the textbook form of the 1% claim, and the 65.7 to 199 band is just the width of the rounding window. It adds no physics and no testable prediction beyond the source.
- **Verdict.** Not worth keeping. It is a tautology given the axioms, and it is already in the literature.
- **Search.** Query: "Fornal Grinstein neutron dark decay branching fraction 1% beam bottle lifetime ratio". Sources: [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2), [arXiv:1811.03086](https://arxiv.org/pdf/1811.03086), [arXiv:1810.00862](https://arxiv.org/pdf/1810.00862), [arXiv:2306.11349](https://arxiv.org/pdf/2306.11349).
