# Conserving baryon number forces a light dark baryon in at least 1 in 200 neutron decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [073-conserving-baryon-number-forces-a-light-dark-baryon-in-at-le-try3.lean](073-conserving-baryon-number-forces-a-light-dark-baryon-in-at-le-try3.lean)

## Result
Suppose the dark species are given baryon numbers in any way that keeps baryon number conserved in every neutron decay channel that actually occurs. Visible species keep their own baryon numbers. Then at least 1/200 of all neutron decays must emit a dark particle that has baryon number at least 1 and is lighter than the neutron.

So the dark sector cannot be "baryon-neutral" under any bookkeeping. The missing visible baryon must be carried away by a dark baryon that sits below the neutron mass. Decays that produce one make up at least half a percent of the total.

## How it follows from the hypothesis
1. **Total rate is positive.** Ordinary beta decay has a positive rate, and every rate is nonnegative. So the total rate is at least the beta rate, which is greater than 0.
2. **Dark rate is a fixed share.** The hypothesis gives darkRate/totalRate ≥ 1/200. Multiplying by the positive total rate gives darkRate ≥ totalRate/200.
3. **Each product is lighter than the neutron.** In a channel with a positive rate, every product's mass is at most the summed mass, because masses are nonnegative. Energy conservation puts that sum below the neutron mass.
4. **Visible products of a dark decay carry no positive baryon number.** Take a dark decay with a positive rate and a visible product in it. If that product had positive baryon number, then by step 3 and `light_baryon` it would be the proton. A dark decay contains no proton, so this is impossible.
5. **A dark product must carry baryon number at least 1 (it is also lighter than the neutron).** Suppose instead that no dark product in such a channel had B ≥ 1 together with a mass below the neutron's. Every dark product would then have B ≤ 0, using step 3 for the mass. By step 4 every visible product also has B ≤ 0. So the channel's total B would be ≤ 0, which contradicts conservation (total B = 1).
6. **Comparing channel by channel.** By step 5, each dark-decay channel with a positive rate falls inside the set of channels that emit a light dark baryon. Channels with zero rate add nothing. So, term by term, the dark-decay indicator is at most the light-dark-baryon indicator.
7. **Summing up.** Both indicator series converge, since each is bounded by the summable rate. Summing the comparison from step 6 gives darkRate ≤ darkBaryonRate(B). Together with step 2, this gives totalRate/200 ≤ darkBaryonRate(B).

## Why the hypothesis is needed
Take the sample world with dark branching 0, so only beta decay happens. Assign B equal to the given baryon numbers, which gives the dark fermion B = 0. Baryon number is then conserved in every channel that occurs. But no channel emits a dark particle with B ≥ 1, so the light-dark-baryon rate is 0, which is less than 1/200 of the total rate of 1. The argument depends on a dark channel with a positive rate, and only the hypothesis supplies one.

```lean
/-- A final state emitting a dark particle that carries baryon number at least one
(under the assignment `B`) and is lighter than the neutron. -/
def World.DarkBaryonEmission (w : World) (B : Fin w.n → ℤ) (s : Multiset (Fin w.n)) : Prop :=
  ∃ i ∈ s, w.dark i ∧ 1 ≤ B i ∧ w.mass i < neutronMass

/-- Total rate of decays emitting such a light dark baryon. -/
def World.darkBaryonRate (w : World) (B : Fin w.n → ℤ) : ℝ :=
  ∑' s, Set.indicator {s | w.DarkBaryonEmission B s} w.rate s

/-- For every baryon-number assignment that agrees with the visible one and is conserved
in every occurring decay, at least 1/200 of neutron decays emit a dark baryon lighter
than the neutron. -/
def Result (w : World) : Prop :=
  ∀ B : Fin w.n → ℤ, (∀ i, ¬ w.dark i → B i = w.baryon i) →
    (∀ s, 0 < w.rate s → (s.map B).sum = 1) →
    w.totalRate / 200 ≤ w.darkBaryonRate B
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says what `Result` says: for every assignment B that agrees with the visible baryon numbers and is conserved in every channel that occurs, totalRate/200 ≤ darkBaryonRate(B). One English line overreaches slightly: "the dark sector cannot be 'baryon-neutral' under any bookkeeping." That is only true under the conservation premise, and `Result` is vacuous for a B that is not conserved. It is commentary, not the claim itself, so I still mark it YES.
- **FROM_WILD:** The real content is a statement about any single channel, and it comes from the model's assumptions, not the 1% claim. Any decay with a positive rate that has a dark product and no proton must contain a dark particle with B ≥ 1 that is lighter than the neutron. That follows from `energy_cons`, `mass_nonneg`, `light_baryon` and conservation of B. All of these are modelling axioms, and none involves the 1% figure.
- The hypothesis is used once, as darkRate ≥ totalRate/200, and that bound carries straight over to darkBaryonRate. The 1/200 in the result is just the hypothesis's lower bound restated. So the result is "the hypothesis, plus a bookkeeping fact built into the model," and the wild part is decorative.
- **NOVELTY:** Fornal–Grinstein build this in from the start. The dark fermion χ has baryon number 1, which is required for B conservation in n → χγ and n → χφ. Its mass sits in the window 937.900 MeV < m_χ < 939.565 MeV, below the neutron mass, and the beta-decay share is 99%. The result here is a weaker form of that standard setup: it only says "lighter than the neutron," with no nuclear-stability lower bound. Search used: "Fornal Grinstein neutron dark decay dark particle baryon number 1 mass range".
- **Verdict:** Not worth keeping. It restates the hypothesis through the model's axioms, and the physics is already standard in the original paper.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [Dark Side of the Neutron?, arXiv:1811.03086](https://arxiv.org/pdf/1811.03086)
- [Bulk viscosity from neutron decays to dark baryons, arXiv:2509.25838](https://arxiv.org/pdf/2509.25838)
- [Physics World: neutron anomaly might point to dark matter](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
