# A one percent dark branching means at least one neutron decay in 200 visibly loses baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-means-at-least-one-neutron-deca-try2.lean](073-a-one-percent-dark-branching-means-at-least-one-neutron-deca-try2.lean)

## Result
Suppose about one percent of neutron decays are dark. Then in at least one decay in every 200 (counted by rate), the visible products together carry baryon number at most 0. A neutron carries baryon number 1. A detector that sees only Standard Model particles would therefore see visible baryon number go missing in at least 0.5% of all neutron decays. This holds whatever the dark sector looks like.

In Lean, `visBaryon w s` is the total baryon number of the non-dark products of the final state `s`. `violRate w` is the total rate of final states with `visBaryon ≤ 0`. `Result w` says `1/200 ≤ violRate w / totalRate w`.

## How it follows from the hypothesis
1. Take any dark decay channel `s` with nonzero rate. Masses are nonnegative and energy is conserved. So each product of `s` weighs no more than the total mass of `s`, and that total is below the neutron mass (`le_sum'`).
2. Suppose a visible product of `s` had positive baryon number. By step 1 it is lighter than the neutron, so `light_baryon` makes it the proton. A dark decay emits no proton, so this cannot happen. Every visible product of `s` therefore has baryon number at most 0, and so does their sum (`sum_nonpos'`, `vis_le`).
3. Compare the two sums one channel at a time. Each dark-decay term is at most the matching term of `violRate`, and channels with zero rate add nothing to either side (`dark_le_viol`).
4. Both sums are summable, so `hasSum_le` gives `darkRate ≤ violRate`.
5. The total rate is nonnegative, so dividing by it keeps the inequality. The hypothesis gives `1/200 ≤ darkRate/totalRate`, so `1/200 ≤ violRate/totalRate`.

The number 1/200 is the hypothesis's own lower bound. A smaller dark branching would give a weaker bound in proportion. The upper bound of 3/200 is not used.

## Why the hypothesis is needed
Take the sample world with zero dark branching. The only channel with nonzero rate is ordinary beta decay, and every product in it is visible. So its visible baryon number is the full baryon count, which is 1 (`vis_of_visible`). That gives `violRate = 0`, and the Result fails (`needs`). The world axioms enforce baryon conservation only for purely visible decays. The rate of apparent baryon loss can be zero, and only the dark branching pushes it up to one in 200.

```lean
open Classical in
/-- Total baryon number carried by the visible (non-dark) products of a final state. -/
def visBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Total rate of decays whose visible products carry baryon number at most zero. -/
def violRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | visBaryon w s ≤ 0} w.rate s

/-- At least one neutron decay in 200 shows apparent loss of visible baryon number. -/
def Result (w : World) : Prop :=
  1 / 200 ≤ violRate w / w.totalRate
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches `Result`. It says the visible products have baryon number ≤ 0 in at least 1/200 of decays, counted by rate. `beta_pos` makes `totalRate` greater than 0, so the division is safe. The phrase "whatever the dark sector looks like" only holds inside the World axioms, but those axioms do allow any dark spectrum, so I don't count it as overclaiming.

**From the wild part: no.** The hypothesis is only used to supply the number 1/200. The real content is the inequality darkRate ≤ violRate, and that comes from the definitions and the modelling assumptions alone:
- `DarkDecay` is defined as "contains a dark particle and no proton".
- `light_baryon` says the proton is the only visible baryon lighter than the neutron.
- Energy conservation keeps every product lighter than the neutron.

Together these mean a dark channel has no visible baryons at all. The hypothesis's bound then passes straight through a monotone sum comparison (`hasSum_le`), and its upper bound is never used. Physically the result restates the premise: if a neutron decays with no proton out, visible baryon number has gone missing. That missing proton is exactly why the dark channel goes uncounted in beam experiments, and the reason the scenario was proposed in the first place. The "why the hypothesis is needed" section only shows that the zero-branching world gives zero, which is just as instantiated and decorative.

**Novelty: known.** Fornal and Grinstein, and the follow-up work, state outright that the dark final state χ carries baryon number. In other words, visible baryon number goes missing in each dark decay. The beam lifetime counts protons, so this deficit is the whole premise of the model. Search: "Fornal Grinstein neutron dark decay baryon number dark particle carries baryon number beam bottle protons".

**Verdict:** Not worth keeping. It is a definitional repackaging of the hypothesis.

Sources:
- [arXiv 1801.01124 (Fornal & Grinstein)](https://arxiv.org/abs/1801.01124)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Fornal BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
- [Cornell Dark Neutron slides](https://conferences-dev.lbl.gov/event/137/contributions/458/attachments/370/1836/21-0-Cornell_Dark_Neutron.pdf)
- [Neutron's Dark Secret review (2007.13931)](https://ar5iv.arxiv.org/html/2007.13931)
- [arXiv 2306.11349](https://web3.arxiv.org/pdf/2306.11349)
