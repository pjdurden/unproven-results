# A one percent dark branching forces an open protonless channel that emits a neutral dark particle lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-an-open-protonless-chann-try1.lean](073-a-one-percent-dark-branching-forces-an-open-protonless-chann-try1.lean)

## Result
Suppose about one percent of free neutron decays are dark. Then the neutron has a decay channel with a nonzero rate and no proton in the final state. That channel emits a dark-sector species that is electrically neutral and lighter than the neutron (mass below 939.565 MeV).

In physical terms, the beam method cannot see this channel because it counts protons. The channel also needs a dark particle light enough to be produced, so its mass must be below the neutron mass.

## How it follows from the hypothesis
1. `total_pos`: ordinary beta decay has a positive rate, and every rate is nonnegative and summable. So the total decay rate is strictly positive.
2. `dark_pos`: the hypothesis gives darkRate / totalRate ≥ 1/200. Suppose darkRate ≤ 0. Since totalRate⁻¹ > 0, this gives darkRate · totalRate⁻¹ ≤ 0, which contradicts 1/200 ≤ darkRate / totalRate. So the dark rate is strictly positive.
3. `exists_dark_channel`: suppose no final state were both open (rate > 0) and a dark decay. Then every term of the indicator series that defines darkRate would be zero. Either the state is not a dark decay, or its rate is nonnegative and not positive, so it is zero. The series would then sum to 0, which contradicts step 2. So some final state s has a positive rate, contains a dark species i, and contains no proton.
4. `main`: write s = i ::ₘ t. Energy conservation gives mass i + Σ_t mass < neutronMass. All masses are nonnegative, so mass i < neutronMass. The axiom `dark_neutral` gives charge i = 0.

## Why the hypothesis is needed
Take the sample world with dark branching b = 0. Its only open channel is p e⁻ ν̄, and that channel contains the proton. The dark channel {χ, γ} exists as a final state, but its rate is 0. So no open channel is free of protons, and Result fails (`needs`). Without the dark branching, the conservation laws alone never force a protonless decay or a light dark particle to appear.

```lean
/-- The free neutron has an open decay channel with no proton in the final state,
which emits an electrically neutral dark-sector particle lighter than the neutron. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    ∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass ∧ w.charge i = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result` and no more: there is an open channel (rate > 0) with no proton, and it contains a dark species that is neutral and lighter than 939.565 MeV.
- **Not from the wild part (the hypothesis barely matters).** The proof uses only one fact from the hypothesis: darkBranching ≥ 1/200 implies darkRate > 0. Any positive dark branching ratio, however tiny, would give the same Result. So the "about one percent" claim, which is the actual wild part, does no work. The rest just unfolds definitions:
  - A positive sum of an indicator series means some term is positive. That is a channel that meets `DarkDecay` (dark species present, no proton), which is exactly the protonless part of Result.
  - "Lighter than the neutron" comes from the modelling axiom `energy_cons` together with `mass_nonneg`.
  - "Electrically neutral" is the axiom `dark_neutral`, assumed outright.
  - Result is therefore just "darkRate > 0" restated, with two of the World's assumptions attached. It is a weakening of the hypothesis, not a consequence of it.
  - The `needs` example (b = 0) only shows that some dark rate is required. It does not show that one percent is required.
- **Physically empty and already known.** Fornal and Grinstein (2018) already state a much sharper result. For the χγ channel they require 937.900 < m_χ < 938.783 MeV, where the lower bound comes from the stability of ⁹Be. They also note that the dark channel has no proton, which is the whole reason beam and bottle lifetimes could differ. The Lean Result recovers only the trivial bound m_χ < m_n.
- **Search:** "Fornal Grinstein neutron dark decay dark particle mass range 937.9 938.8 MeV neutral". This found the original paper and its press coverage, which confirm the mass window and the neutral final states.
- **Verdict:** Not worth keeping. It is a definitional restatement and does not use the one-percent figure.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124v2)
- [Physics World: neutron anomaly might point to dark matter](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
- [arXiv:2203.02758](https://arxiv.org/pdf/2203.02758)
