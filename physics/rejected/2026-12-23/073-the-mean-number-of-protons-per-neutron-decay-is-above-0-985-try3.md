# The mean number of protons per neutron decay is above 0.985 and at most 0.995

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [073-the-mean-number-of-protons-per-neutron-decay-is-above-0-985-try3.lean](073-the-mean-number-of-protons-per-neutron-decay-is-above-0-985-try3.lean)

## Result
Count the protons emitted in each decay, then average over all free-neutron decays, weighting each final state by its rate. Under the hypothesis this mean proton yield is above 197/200 and at most 199/200. The converse also holds: a yield in that window forces the dark branching fraction to round to one percent. So the hypothesis is equivalent to a claim about one measurable number, the average proton multiplicity of neutron decay.

## How it follows from the hypothesis
1. **No final state has two protons** (`count_le_one`). Two protons weigh 2 × 938.272 MeV, which is more than the neutron's 939.565 MeV. Masses are non-negative and energy is conserved, so every decay with nonzero rate emits at most one proton.
2. **A decay whose products are all visible emits a proton** (`visible_has_proton`). Baryon conservation makes the visible baryon numbers add to 1, so some product has positive baryon number. That product weighs no more than the sum of all product masses, so it is lighter than the neutron. It is visible, so `light_baryon` says it is the proton.
3. **Every decay is either a proton decay or a dark decay, never both** (`rate_split`). If a proton is present, the decay is not dark by definition. If no proton is present, step 2 says some product is dark. So in each final state, rate = proton part + dark part. Summing gives total rate = proton rate + dark rate (`total_split`).
4. **The yield equals the proton rate divided by the total rate** (`rate_count`). By step 1, a decay with nonzero rate emits 1 proton if a proton is present and 0 otherwise. So rate × count is exactly the rate restricted to proton channels.
5. **The yield is 1 minus the dark fraction** (`yield_eq`). This uses steps 3 and 4, plus the fact that the total rate is positive because beta decay has positive rate (`total_pos`).
6. The hypothesis says the dark fraction B satisfies 1/200 ≤ B < 3/200. So 197/200 < 1 − B ≤ 199/200 (`main`). The same inequalities run backwards give `reverse`.

## Why the hypothesis is needed
The model alone gives yield = 1 − B and allows any B in [0, 1). In the sample world with no dark channel, every decay emits exactly one proton, so the yield is 1. That breaks the upper bound 199/200 (`needs`). The yield falls below 1 only when some decays emit no proton, and step 2 shows those decays must be dark.

```lean
/-- Mean number of protons emitted per free-neutron decay (rate-weighted average). -/
def World.protonYield (w : World) : ℝ :=
  (∑' s, w.rate s * (s.count w.proton : ℝ)) / w.totalRate

/-- The average proton multiplicity of neutron decay lies in (0.985, 0.995]. -/
def Result (w : World) : Prop :=
  197 / 200 < w.protonYield ∧ w.protonYield ≤ 199 / 200
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says the rate-weighted mean proton count per neutron decay is in (0.985, 0.995]. That is exactly what `Result` says: 197/200 < protonYield ≤ 199/200. The longer write-up correctly says the result is *equivalent* to the hypothesis, and it doesn't claim more than Lean proves.

**From the wild part: no.** The proof sketch shows the result is a restatement of the hypothesis. The modelling assumptions alone give protonYield = 1 − darkBranching: two protons are too heavy to be emitted together, every visible decay contains a proton, and proton decays and dark decays don't overlap. After that, the hypothesis 1/200 ≤ B < 3/200 just becomes 197/200 < 1 − B ≤ 199/200 by flipping the inequality. The author proves the converse too (`reverse`), so Result and Hypothesis are logically equivalent within the model. All the physics in the derivation (energy, baryon number, the proton as the only light visible baryon) comes from the `World` structure, not from the dark-decay claim. The wild claim is only renamed: "1% dark" becomes "0.99 protons per decay". No new consequence is drawn from it.

**Novelty: known.** Br(n → p + anything) = 1 − Br(dark) ≈ 0.99 is the starting point of Fornal & Grinstein 2018. The beam method counts protons, so τ_beam = τ_bottle / Br(n→p+X), and the paper gets its ~1% from that ratio. The proton yield (≤1 proton per decay, so mean multiplicity = branching into proton states) is exactly the quantity beam experiments measure. It's textbook-level within this literature. Search: "neutron lifetime anomaly beam bottle ratio branching fraction proton final state Br(n→p+anything)". It found the relation stated directly in the original paper and in follow-ups.

Verdict: not worth keeping. It's a tautological re-encoding of the hypothesis, already stated in the source paper.

Sources:
- [Fornal & Grinstein, Dark Matter Interpretation of the Neutron Decay Anomaly (arXiv:1801.01124)](https://arxiv.org/pdf/1801.01124)
- [Neutron Lifetime Discrepancy as a Sign of a Dark Sector? (arXiv:1810.00862)](https://arxiv.org/pdf/1810.00862)
- [Neutron's Dark Secret (arXiv:2007.13931)](https://arxiv.org/pdf/2007.13931)
- [arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349)
- [On the neutron lifetime anomaly (arXiv:2104.07265)](https://arxiv.org/pdf/2104.07265)
