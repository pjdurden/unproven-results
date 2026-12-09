# A one percent dark branching means a neutron bottle held for one beam lifetime keeps between e^(-200/197) and e^(-200/199) of its neutrons

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-means-a-neutron-bottle-held-for-try2.lean](073-a-one-percent-dark-branching-means-a-neutron-bottle-held-for-try2.lean)

## Result
A bottle experiment measures how many stored neutrons survive. After a waiting time t, the surviving fraction is exp(-t/τ_bottle). Suppose the waiting time is the lifetime a beam experiment would report, τ_beam, which comes from counting emitted protons. Then the surviving fraction is

S = exp(-τ_beam/τ_bottle).

Result: S lies strictly above e^(-200/197) and at or below e^(-200/199). Both bounds are below 1/e, so after one "beam lifetime" fewer than 1/e of the neutrons remain. In a world with no dark decays S is exactly 1/e, which breaks the upper bound.

The bound follows from a fact about channels that is not part of any definition. Baryon conservation, energy conservation and the uniqueness of the light visible baryon together force every decay channel with nonzero rate to be either proton-emitting or a dark decay. So the proton-counting rate is exactly the total rate minus the dark rate. The theorem `reverse` shows the converse too: this survival window forces the dark branching back into [1/200, 3/200).

## How it follows from the hypothesis
1. `channel_cases`: take a channel with nonzero rate, no proton and no dark particle. It is purely visible, so `baryon_cons` gives visible baryon sum 1. That means some product i has positive baryon number. Masses are nonnegative, so mass i is at most the total mass of the channel, which is below the neutron mass (`energy_cons`). Then `light_baryon` gives i = proton, a contradiction. So every channel with nonzero rate contains a proton or is a DarkDecay.
2. `rate_split`: no channel is both (a DarkDecay has no proton), so for every channel the rate equals its proton-indicator part plus its dark-indicator part.
3. `total_split`: summing step 2 over all channels gives totalRate = protonRate + darkRate.
4. `total_pos`: totalRate ≥ rate(p e ν̄) > 0.
5. `ratio_eq`: τ_beam/τ_bottle = totalRate/protonRate.
6. `main`: the hypothesis gives T/200 ≤ D < 3T/200. Step 3 gives P = T − D, so 197T < 200P ≤ 199T and P > 0. Therefore 200/199 ≤ T/P < 200/197. Since exp is strictly increasing, S = exp(-T/P) lies in (e^(-200/197), e^(-200/199)].
7. `reverse`: the window forces T/P ≥ 200/199 > 0, so P > 0. Reversing the inequalities of step 6 with D = T − P gives 1/200 ≤ D/T < 3/200.

## Why the hypothesis is needed
In `sample 0` the dark branching is zero. Step 3 then makes the proton rate equal the total rate, so the two lifetimes coincide and S = e^(-1). Since e^(-1) > e^(-200/199), Result fails there. The lower bound of the hypothesis produces the upper bound on S, and the upper bound of the hypothesis produces the lower bound on S. The theorem `reverse` shows Result is exactly as strong as the hypothesis.

```lean
/-- Fraction of a stored neutron population still present after waiting one
beam-measured lifetime: exp(-τ_beam / τ_bottle). -/
def World.survivalAtBeamLifetime (w : World) : ℝ :=
  Real.exp (-(w.beamLifetime / w.bottleLifetime))

/-- A bottle held for one beam lifetime retains strictly more than e^(-200/197)
and at most e^(-200/199) of its neutrons (in particular, fewer than 1/e). -/
def Result (w : World) : Prop :=
  Real.exp (-(200 / 197)) < w.survivalAtBeamLifetime ∧
    w.survivalAtBeamLifetime ≤ Real.exp (-(200 / 199))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches Result exactly: S is strictly above e^(-200/197) and at or below e^(-200/199). The extra remarks are true side observations and add nothing to the claim. Both bounds are below 1/e, and S = 1/e when there is no dark branching.
- **FROM_WILD: why NO.** Result is just the hypothesis written in different units.
  - The only bridge between them is total = proton rate + dark rate. That comes from the modelling assumptions: baryon number and energy conservation, plus the rule that the proton is the only light visible baryon. It does not come from the wild claim.
  - The definitions set τ_beam = 1/protonRate and τ_bottle = 1/totalRate. With them, τ_beam/τ_bottle = 1/(1 − dark branching). That is algebra built into the definitions.
  - Result then just applies a monotone function, exp(−1/(1−x)), to the hypothesis's range [1/200, 3/200).
  - The proof's own `reverse` theorem shows the two statements are equivalent. So Result is a reparametrisation of the hypothesis and derives nothing new from it.
  - Only the rounded "1%" is used, and only as a numerical window. No physics of the dark sector is involved.
- **Bottle survival framing.** Saying S is the fraction left after one beam lifetime is a relabelling. exp(−τ_beam/τ_bottle) carries the same information as the lifetime ratio.
- **NOVELTY: KNOWN.** This is the starting relation of the Fornal–Grinstein paper: τ_beam = τ_bottle / Br(n → p + anything), with Br ≈ 99% for the 1% dark channel. The 2023 review repeats it as its Eq. (8): τ_bottle = τ_beam · Br(n → p + anything).
- **Verdict: not worth keeping.** The theorem is a correct tautology. Its physical content is the definition of the beam/bottle discrepancy that motivated the hypothesis in the first place.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2)
- [Neutron Dark Decay review, arXiv:2306.11349](https://arxiv.org/pdf/2306.11349)
- [arXiv:1810.00862](https://ar5iv.labs.arxiv.org/html/1810.00862)
- [OSTI record of Fornal & Grinstein](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
