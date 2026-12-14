# Dark neutron decays force baryon number into the dark sector or break it, in at least 0.5% of decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [073-dark-neutron-decays-force-baryon-number-into-the-dark-sector-try3.lean](073-dark-neutron-decays-force-baryon-number-into-the-dark-sector-try3.lean)

## Result
Call a neutron decay channel *baryon-anomalous* if one of two things holds:
- it changes baryon number (the total baryon number of the final state is not 1), or
- it emits a dark particle that is electrically neutral, lighter than the neutron and carries positive baryon number.

If the hypothesis holds, baryon-anomalous channels make up at least 1/200 of the total neutron decay rate, and their total rate is strictly positive. So if about one percent of neutron decays go into the dark, at least half a percent of all decays do one of two things: they hand baryon number to a neutral dark particle lighter than the neutron, or they violate baryon number outright. No decay can simply vanish while its baryon number stays in the visible sector.

## How it follows from the hypothesis
1. Every mass is nonnegative. So any particle in a channel that occurs weighs no more than the total final-state mass. By energy conservation, that particle is lighter than the neutron (`mass_le_sum`, `mass_nonneg_sum`).
2. Take a dark decay channel with nonzero rate. It contains no proton. Suppose some particle in it has positive baryon number. If that particle were visible, it would be a visible baryon lighter than the neutron, so by `light_baryon` it would be the proton, which is impossible. So the particle is dark, and dark particles are neutral (`dark_anomalous`).
3. If a dark channel conserves baryon number, some member must have positive baryon number, because a sum of nonpositive baryon numbers cannot equal 1 (`sum_nonpos_of`). By step 2, that member is a neutral dark baryon lighter than the neutron. If the channel does not conserve baryon number, it violates it. Either way, every dark channel with nonzero rate is baryon-anomalous.
4. So, channel by channel, the dark-decay rate is at most the baryon-anomalous rate (`ind_le`). Both indicator series are summable, because the rates are nonnegative and summable (`ind_summable`). Comparing the two sums gives darkRate ≤ anomalousRate.
5. The hypothesis forces the total rate to be positive, since a zero total would make the branching fraction 0. It also gives darkRate = B · totalRate with B ≥ 1/200. So anomalousRate ≥ totalRate/200 > 0.

## Why the hypothesis is needed
Take the sample world with zero dark branching. Its only channel is ordinary beta decay to p e ν̄. That channel conserves baryon number and contains no dark particle. So the baryon-anomalous rate is exactly 0 while the total rate is 1, and the Result fails (`needs`).

The Result is also strictly weaker than the hypothesis, so it is not a rewording of the dark branching fraction:
- It gives no upper bound.
- It can count channels that contain a proton, such as p e χ with χ carrying baryon number.

```lean
/-- A final state is baryon-anomalous if it changes baryon number, or contains a neutral
dark particle lighter than the neutron that carries positive baryon number. -/
def BaryonAnomalous (w : World) (s : Multiset (Fin w.n)) : Prop :=
  (s.map w.baryon).sum ≠ 1 ∨
    ∃ i ∈ s, w.dark i ∧ 0 < w.baryon i ∧ w.charge i = 0 ∧ w.mass i < neutronMass

/-- Total rate of baryon-anomalous neutron decays. -/
def anomalousRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | BaryonAnomalous w s} w.rate s

/-- At least half a percent of all neutron decays are baryon-anomalous, and this rate is positive. -/
def Result (w : World) : Prop :=
  w.totalRate / 200 ≤ anomalousRate w ∧ 0 < anomalousRate w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: anomalous rate ≥ totalRate/200 and > 0, with "baryon-anomalous" defined as the same two-part condition. Two loose phrasings, neither of which goes beyond what `Result` proves:
  - "Hand baryon number to a neutral dark particle" is stronger than the Lean. The Lean only requires such a particle to be in the final state.
  - "No decay can simply vanish while its baryon number stays visible" is an informal gloss of the per-channel lemma.
- **Not from the wild part.** All the content is in the per-channel step: every allowed dark channel is baryon-anomalous. That step comes only from the modelling axioms: `light_baryon`, `dark_neutral`, `energy_cons` plus nonnegative masses, the rule that a dark decay emits no proton, and `baryon_cons` covering only fully visible states. None of it uses the ~1% claim.
  - The hypothesis only passes a number through. `darkRate ≤ anomalousRate` holds in every `World`, and the 1/200 bound is just the hypothesis's lower bound restated. Put any constant in the hypothesis and the same constant comes out.
  - The `needs` counterexample (zero dark branching gives zero anomalous rate) shows only that some dark rate is needed for a positive bound. It does not show that the "one percent" claim does any work.
  - So in substance this is "dark rate ≥ 0.5% ⇒ anomalous rate ≥ 0.5%", where dark ⊆ anomalous by construction.
- **Modelling artefact.** `baryon : Fin n → ℤ` cannot represent fractional dark baryon number. Strumia's variant has three dark fermions with B = 1/3 each. The disjunction in the result would still cover it, but the formalisation cannot express that model.
- **Already known.** The physics is standard Fornal–Grinstein reasoning. Their final states contain no proton, so either baryon number is violated or the dark particle carries it. Their dark fermion χ carries baryon number and lies in a narrow mass window just below the neutron mass. Later work (neutron-star bounds, Strumia's B = 1/3 variant) builds on that baryon-number assignment. Nothing new here.
- **Searches.** One web search: "Fornal Grinstein neutron dark decay dark particle must carry baryon number". Sources:
  - [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2)
  - [ar5iv 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
  - [OSTI record](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
  - [Fornal, BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
  - [arXiv:1802.08282 (neutron stars)](https://ar5iv.labs.arxiv.org/html/1802.08282)
  - [arXiv:2203.02758](https://arxiv.org/pdf/2203.02758)
- **Verdict.** Not worth keeping. It is a bookkeeping consequence of the model's axioms with the hypothesis's number copied into the conclusion.
