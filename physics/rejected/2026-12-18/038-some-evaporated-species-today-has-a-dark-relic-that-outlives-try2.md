# Some evaporated species today has a dark relic that outlives its Hawking phase at least 40 times and has interior volume per mass of at least 10^23 l_P^3/m_P

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [038-some-evaporated-species-today-has-a-dark-relic-that-outlives-try2.lean](038-some-evaporated-species-today-has-a-dark-relic-that-outlives-try2.lean)

## Result
In every world satisfying the hypothesis, there is a primordial species i < n with all of the following:
- it has finished Hawking evaporation;
- its end-state objects have a strictly positive present mass density, numDens_i · remMass_i > 0;
- those objects have zero non-gravitational cross-section;
- each object's lifetime after evaporation is at least 40 times the Hawking evaporation time of the hole it came from;
- its interior volume satisfies 10^23 · l_P^3 · remMass_i ≤ m_P · remVol_i. Put another way, the mean interior density is at most 10^-23 Planck masses per Planck volume, even though the object has Planck-scale mass.

## How it follows from the hypothesis
1. The hypothesis gives ρ_DM/100 ≤ ρ_rem, and ρ_DM > 0, so ρ_rem > 0.
2. ρ_rem is a finite sum over species. Comparing it with the zero sum (`Finset.exists_lt_of_sum_lt`) gives a species i < n whose summand is strictly positive.
3. A summand is either 0 or numDens_i · remMass_i. Since this one is positive, its condition holds, so species i has evaporated, and numDens_i · remMass_i > 0.
4. Apply the hypothesis's per-species clause to the evaporated species i. This gives remMass_i ≤ 10 m_P, remLife_i ≥ t_P x^4, remVol_i ≥ x^4 l_P^3 and remCross_i = 0, where x = m0_i/m_P.
5. The macroscopic assumption gives x ≥ 10^6. With π ≤ 4, this gives 40 · 5120 π ≤ 819200 ≤ x.
6. Lifetime: 40 · t_evap = (40 · 5120 π) · t_P x^3 ≤ x · t_P x^3 = t_P x^4 ≤ remLife_i. The m^4 lifetime law beats the m^3 evaporation law by one factor of x, and that factor is large.
7. Volume: x^4 ≥ (10^6)^4 = 10^24, so remVol_i ≥ 10^24 l_P^3. Then 10^23 l_P^3 · remMass_i ≤ 10^23 l_P^3 · 10 m_P = m_P · 10^24 l_P^3 ≤ m_P · remVol_i.

## Why the hypothesis is needed
In the world `wNo`, the same macroscopic holes evaporate but leave no remnant, so remMass = 0. No species then has positive end-state mass density, and Result fails. The result relies on these parts of the hypothesis:
- the lower bound on the dark-matter share, which forces such a species to exist;
- the Rovelli–Vidotto lifetime scaling t_P (m0/m_P)^4, which beats Hawking's m^3 law;
- the interior-volume clause together with the Planck-scale mass cap, which together give the volume-to-mass ratio;
- the zero cross-section.

A generic Planck relic with no lifetime or interior-volume law gives neither the factor 40 nor the 10^23 ratio.

```lean
/-- Some evaporated species has dark end-state objects with positive present mass
density, whose lifetime is at least 40 Hawking evaporation times, and whose interior
volume per unit mass is at least 10^23 Planck volumes per Planck mass. -/
def Result (w : World) : Prop :=
  ∃ i, i < w.n ∧ w.evaporated i ∧ 0 < w.numDens i * w.remMass i ∧
    w.remCross i = 0 ∧
    40 * w.evapTime i ≤ w.remLife i ∧
    10 ^ 23 * w.lP ^ 3 * w.remMass i ≤ w.mP * w.remVol i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English summary lines up with `Result`. Some evaporated species has positive mass density today. Its relic has zero cross-section, so it is dark. The relic's lifetime is at least 40 times its evaporation time. Its volume per mass is at least 10^23 Planck volumes per Planck mass. Nothing beyond `Result` is claimed.
- **Not from the wild part.** `Result` is a weaker copy of the hypothesis's per-species clause. The hypothesis states as axioms that lifetime ≥ t_P x^4, interior volume ≥ x^4 l_P^3, mass ≤ 10 m_P, and cross-section = 0. The rest is arithmetic on the modelling assumption x = m0/m_P ≥ 10^6.
  - The factor 40 comes only from 40·5120π ≤ 10^6 ≤ x.
  - The 10^23 comes from (10^6)^4 / 10.
  - The 1% dark-matter clause only shows that at least one such species exists.
  - Nothing physical is derived; the specific numbers come from the arbitrary 10^6 cutoff. Change the macroscopic bound and the constants change, so the numbers reflect the model's settings, not the hypothesis.
  - "Lifetime grows as m^4 while evaporation grows as m^3, so the remnant lives longer" is assumed in the input, so the proof does not establish it.
- **Novelty.** The fact that the white-hole phase (∝ m^4) outlasts the black-hole phase (∝ m^3), with large interiors, is the central statement of the source papers. [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2) and [arXiv:1804.04147](https://arxiv.org/abs/1804.04147v2) state it explicitly, and the [2024 review](https://arxiv.org/pdf/2407.09584) covers it too. A critique of the dark-matter scenario exists: [Closer look at white hole remnants](https://ar5iv.labs.arxiv.org/html/2101.01949).
- **Verdict.** Not worth keeping. It restates the hypothesis with numbers set by the model's 10^6 cutoff.

Search used: "Rovelli Vidotto white hole remnant lifetime m^4 longer than Hawking evaporation time m^3 interior volume dark matter".

Sources:
- https://arxiv.org/abs/1805.03872v2
- https://arxiv.org/abs/1804.04147v2
- https://arxiv.org/pdf/2407.09584
- https://ar5iv.labs.arxiv.org/html/2101.01949
