# In at least 1/200 of neutron decays the visible products carry no positive baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [073-in-at-least-1-200-of-neutron-decays-the-visible-products-car-try3.lean](073-in-at-least-1-200-of-neutron-decays-the-visible-products-car-try3.lean)

## Result

Define the visible baryon number of a final state as the total baryon number of its non-dark products. Then at least 1/200 of the total neutron decay rate goes to final states whose visible baryon number is at most 0. An observer who sees only ordinary particles therefore finds baryon number violated by at least one full unit in at least half a percent of free neutron decays. If baryon number is conserved, the dark particles must carry the neutron's baryon number, so the dark sector must contain dark baryons.

## How it follows from the hypothesis

1. Partial sums of nonnegative masses bound each term. If a final state has positive rate, energy conservation says the total mass is below the neutron mass. Masses are nonnegative, so every product in that state is lighter than the neutron (`le_map_sum`).
2. Dark decays contain no visible baryons. Take a final state with positive rate, a dark product and no proton. Any visible product with positive baryon number is lighter than the neutron by step 1, so `light_baryon` makes it the proton. That is a contradiction, so every visible product has baryon number at most 0, and so does their sum (`map_sum_nonpos`, `dark_visible_baryon`).
3. Comparing rates channel by channel. For every final state, the dark-decay indicator is at most the indicator of "visible baryon number at most 0". Channels with zero rate contribute nothing, and channels with positive rate follow from step 2 (`indicator_le`). Both indicator families are summable, so `hasSum_le` gives darkRate ≤ lostBaryonRate.
4. The total rate is positive. Under the hypothesis, darkRate / totalRate ≥ 1/200. The total rate is a sum of nonnegative terms, and if it were 0 the ratio would be 0. So totalRate > 0.
5. Clearing the denominator gives darkRate ≥ totalRate / 200. Combined with step 3, this gives totalRate ≤ 200 · lostBaryonRate.

## Why the hypothesis is needed

The structural axioms do not require any dark decay. In the sample world with dark branching 0, the only channel with positive rate is p e⁻ ν̄. It is purely visible, so baryon conservation fixes its visible baryon number at 1. Every channel then contributes 0 to the apparent baryon-loss rate, while the total rate is 1, so the Result fails (`needs`). The 1% dark branching is what forces a nonzero rate of apparent baryon loss, and its lower edge sets the 1/200 bound.

```lean
open Classical in
/-- Baryon number carried by the visible (non-dark) products of a final state. -/
def World.visibleBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Total rate of decays whose visible products carry no positive baryon number. -/
def World.lostBaryonRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.visibleBaryon s ≤ 0} w.rate s

/-- At least 1/200 of all neutron decays show an apparent loss of baryon number. -/
def Result (w : World) : Prop :=
  w.totalRate ≤ 200 * w.lostBaryonRate
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The one-line claim matches Result. The decays counted are those whose visible products have a total baryon number of 0 or less, and they make up at least 1/200 of the total rate. The prose goes further than that. It says "if baryon number is conserved, the dark sector must contain dark baryons," but nothing in the Lean code defines dark-baryon content or assumes a conservation law that covers dark particles. Result says nothing about this. The phrase "an observer… finds baryon number violated" is also an interpretation, not part of the formal statement. Because the English claims more than Result, the answer is NO.
- **FROM_WILD:** The proof uses only the lower half of the hypothesis (dark branching ≥ 1/200) and passes it through two modelling assumptions:
  - DarkDecay is defined to exclude the proton.
  - The `light_baryon` axiom says the proton is the only visible baryon lighter than the neutron.

  Together these make "dark decay ⇒ no visible baryon" almost true by definition. Result is therefore a weaker restatement of the hypothesis: darkRate ≤ lostBaryonRate, so the same 1/200 bound carries over. The steps only sort decays into categories and add up rates. They add no physics and do not use the "one percent" scale in any real way. So the result does not genuinely rest on the wild part of the hypothesis.
- **NOVELTY:** Fornal and Grinstein's original paper already builds this in. The dark particle χ carries baryon number B = 1 so that baryon number is conserved, and n → χγ is a visible state with zero baryon number by construction. Later work on the neutron-star constraint also relies on χ carrying baryon number. The claim that dark decays show up as apparent loss of visible baryon number is therefore standard knowledge, not new.
- **Verdict:** Not worth keeping. It is a tautological weakening of the hypothesis under the model's own definitions, and it is already part of the original proposal.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124v2)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Neutron's Dark Secret review (ar5iv 2007.13931)](https://ar5iv.arxiv.org/html/2007.13931)
- [Consequences of neutron decay inside neutron stars (arXiv:2203.02758)](https://arxiv.org/pdf/2203.02758)
- [Fornal BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
