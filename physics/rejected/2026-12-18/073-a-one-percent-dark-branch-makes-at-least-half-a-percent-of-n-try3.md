# A one percent dark branch makes at least half a percent of neutron decays lose visible baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branch-makes-at-least-half-a-percent-of-n-try3.lean](073-a-one-percent-dark-branch-makes-at-least-half-a-percent-of-n-try3.lean)

## Result

The visible baryon number of a final state is the sum of the baryon numbers of its non-dark products. The neutron starts with baryon number 1. Under the hypothesis, the total decay rate is positive. Decays that actually occur and leave visible baryon number at most 0 make up at least 1/200 of all neutron decays.

A detector that sees only Standard Model particles would therefore see the neutron's baryon number disappear, by at least one unit, in at least half a percent of decays. The model only requires baryon number to be conserved in purely visible decays. The proof also uses energy conservation and the fact that the proton is the only visible baryon lighter than the neutron.

## How it follows from the hypothesis

1. **Total rate is positive.** The total rate is a sum of nonnegative rates, so it is at least 0. If it were 0, the dark branching would be a division by zero, which Lean sets to 0. That contradicts the hypothesis that the branching is at least 1/200.
2. **Dark rate is at least total/200.** Since the total rate is positive, multiplying out the hypothesis gives total/200 ≤ dark rate.
3. **Each product in an occurring decay is lighter than the neutron.** Masses are nonnegative, so each product's mass is at most the summed mass of the final state. Energy conservation makes that sum smaller than the neutron mass.
4. **No visible product of a dark decay has positive baryon number.** Take a dark decay with positive rate. Suppose one of its visible products had positive baryon number. By step 3 that product is lighter than the neutron, so `light_baryon` says it is the proton. A dark decay contains no proton, so this cannot happen.
5. **Each occurring dark decay has visible baryon number at most 0.** Dark products count 0. By step 4, visible products count at most 0. So the sum is at most 0.
6. **Dark rate is at most the baryon-loss rate.** Compare the two rates term by term. A dark channel with positive rate falls in the baryon-loss set by step 5. A channel with zero rate adds nothing to either side. Both indicator series are summable because they lie between 0 and the summable rate, so their sums keep the same order.
7. **Conclusion.** Steps 2 and 6 together give total/200 ≤ dark rate ≤ baryon-loss rate.

## Why the hypothesis is needed

Take the sample world with dark branching 0. The only channel with positive rate is ordinary beta decay, p e⁻ ν̄. All its products are visible, so its visible baryon number equals its full baryon number, which baryon conservation fixes at 1. The baryon-loss rate is therefore 0 while the total rate is 1, so the result fails. Without a dark channel, nothing in the model lets the visible sector lose baryon number.

```lean
open Classical in
/-- Baryon number carried by the visible (non-dark) products of a final state. -/
def visibleBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Rate of neutron decays that actually occur and leave visible baryon number at most 0,
i.e. visible baryon number drops by at least one unit. -/
def baryonLossRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | 0 < w.rate s ∧ visibleBaryon w s ≤ 0} w.rate s

/-- The neutron decays, and at least one in two hundred of its decays erase its baryon
number from the visible world. -/
def Result (w : World) : Prop :=
  0 < w.totalRate ∧ w.totalRate / 200 ≤ baryonLossRate w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches `Result` without adding anything. `Result` says two things: `totalRate > 0`, and the rate of occurring channels with visible baryon number ≤ 0 is at least `totalRate/200`. Two small points. "One percent" in the title really means the hypothesis window [0.5%, 1.5%), and the proof only uses the 1/200 lower bound. "Lose visible baryon number by at least one unit" is fair, because visible baryon number ≤ 0 starting from 1 means a drop of at least 1.
- **FROM_WILD: NO.** The conclusion comes from how the model is built, not from anything physical in the hypothesis.
  - `DarkDecay` is defined to exclude the proton.
  - `light_baryon` says the proton is the only visible baryon lighter than the neutron.
  - `energy_cons` plus `mass_nonneg` say every product is lighter than the neutron.
  - Together these make "dark decay ⇒ visible baryon number ≤ 0" true by definition. So the dark rate is at most the baryon-loss rate, and the hypothesis is only used to supply the 1/200 bound.
  - The result therefore just restates the hypothesis through the modelling assumptions. The baryon-number part holds for any dark branching b > 0, with the threshold copied straight from the hypothesis. The "Why the hypothesis is needed" section only shows the hypothesis is not trivially redundant. Nothing new about the wild claim is derived.
  - There is also a tension in the model. `baryon_cons` is only required for purely visible decays. Leaving dark decays unconstrained like this is a modelling choice, so "visible baryon number disappears" is built in, not derived.
- **NOVELTY: KNOWN.** This is how the Fornal–Grinstein scenario works. The dark fermion χ carries baryon number 1, so n → χγ and similar channels take baryon number out of the visible sector. Final-state masses are kept between m_p − m_e and m_n so the proton stays stable, which is the same role `light_baryon`/energy conservation plays here. Strumia's variant has the neutron decay to three dark fermions, each with baryon number 1/3. The "visible baryon number lost in ~1% of decays" statement is just the branching ratio from the original paper restated.
- Searches: "neutron dark decay dark particle carries baryon number Fornal Grinstein apparent baryon number violation".
- Verdict: not worth keeping. It is a definitional restatement of the hypothesis, and the content is already in the literature.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein, Dark Matter Interpretation of the Neutron Decay Anomaly)](https://arxiv.org/abs/1801.01124v2)
- [OSTI record of the PRL](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [arXiv:2007.13931 (Neutron's Dark Secret, review)](https://arxiv.org/abs/2007.13931)
- [Fornal BLV2020 talk slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
- [arXiv:2203.02758 (Consequences of neutron decay inside neutron stars)](https://arxiv.org/pdf/2203.02758)
