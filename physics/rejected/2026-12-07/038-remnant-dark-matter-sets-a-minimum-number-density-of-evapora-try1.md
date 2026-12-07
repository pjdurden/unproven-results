# Remnant dark matter sets a minimum number density of evaporated holes and a minimum cosmic age

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [038-remnant-dark-matter-sets-a-minimum-number-density-of-evapora-try1.lean](038-remnant-dark-matter-sets-a-minimum-number-density-of-evapora-try1.lean)

## Result
In every world where the hypothesis holds, two things are true:

1. **Minimum cosmic age.** The universe is older than 5120 π · 10^18 Planck times. This is the evaporation time of the lightest allowed hole, one of 10^6 Planck masses.
2. **Minimum number density.** Count only the species that have already finished evaporating, and let N be their combined present number density. Then
   ρ_DM ≤ 1000 · m_P · N.
   So N is at least ρ_DM / (1000 m_P). Take ρ_DM ≈ 2 × 10^-27 kg/m^3 and m_P ≈ 2 × 10^-8 kg. Then N is at least about 10^-22 per cubic metre, which is roughly one evaporated hole in every cube 20,000 km on a side.

The bound counts objects, not mass. The holes formed with at least 10^6 Planck masses, but that starting mass plays no part in the bound. What matters is that each hole leaves at most 10 Planck masses behind.

## How it follows from the hypothesis
1. **Remnants exist.** The hypothesis says ρ_DM/100 ≤ ρ_rem. Since ρ_DM > 0, this gives ρ_rem > 0, so ρ_rem ≠ 0.
2. **Some species finished evaporating.** ρ_rem is a finite sum, so at least one term is nonzero (`Finset.exists_ne_zero_of_sum_ne_zero`). A term is nonzero only when its condition holds. So some species i < n has already evaporated, meaning evapTime i < t_Univ.
3. **Lower bound on evaporation time.** Every hole is macroscopic, so m0/m_P ≥ 10^6. Then (m0/m_P)^3 ≥ 10^18, so evapTime ≥ 5120 π t_P · 10^18 (`evap_lower`). Together with step 2, this proves part 1.
4. **Each remnant contributes at most 10 m_P.** Compare ρ_rem with the density of evaporated holes one term at a time:
   - If a term's condition holds, its species has evaporated. The hypothesis then caps the remnant mass at 10 m_P, so numDens · remMass ≤ 10 m_P · numDens.
   - If a term's condition fails, the term is 0. That is at most the matching term on the other side, which is either 10 m_P · numDens or 0.
   Summing gives ρ_rem ≤ 10 m_P · N.
5. **Combine.** From step 4 and the hypothesis, ρ_DM/100 ≤ ρ_rem ≤ 10 m_P · N. Multiplying by 100 gives ρ_DM ≤ 1000 m_P · N, which is part 2.

## Why the hypothesis is needed
Without the hypothesis, nothing requires any hole to have evaporated yet. Take a world with t_P = 1 whose present age is 1 Planck time. Since π > 3, the claim 5120 π · 10^18 < 1 is false, so part 1 of the Result fails. Part 2 also depends on the hypothesis, because both the 10 m_P mass cap and the 1% share of dark matter come only from it.

```lean
open Classical in
/-- Present total number density of the primordial species that have
already finished Hawking evaporation. -/
def World.evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, (if w.evaporated i then w.numDens i else 0)

/-- The universe is older than the evaporation time of the lightest
macroscopic hole, and the evaporated holes are numerous enough that one
per 1000 Planck masses of dark matter exists today. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * w.evapNumDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English states both conjuncts of `Result` correctly. Part 1 is 5120π·t_P·10^18 < t_Univ. Part 2 is ρ_DM ≤ 1000·m_P·N, where N sums the number densities of evaporated species only. The numbers check out: 2×10⁻²⁷ / (1000 × 2×10⁻⁸) = 10⁻²² m⁻³, and the cube root of 10²² m³ is about 2.2×10⁷ m, so "a cube about 20,000 km on a side" is right. The worked example and the counterexample showing the hypothesis is needed are commentary, not added claims. The only small overreach is the label "lightest allowed hole", which is just the `macroscopic` floor. It doesn't change the content.
- **FROM_WILD = NO.** The result is bookkeeping on the parameters the formalizer chose, not a consequence of the physics in the hypothesis.
  - Part 2 is just (dark-matter share) ÷ (maximum mass per object) = (minimum number of objects). The "1%" and "≤10 m_P" figures are arbitrary bounds written into `Hypothesis`. The 1000 is simply 100 × 10. Nothing distinctive to Rovelli–Vidotto is used: no tunnelling, no m⁴ lifetime, no large interior volume, no zero cross-section. Any claim that "Planck-mass relics are ≥1% of dark matter" gives the same bound, whether the relics are white holes, Hawking relics, or something else.
  - Part 1 says only that if some evaporated remnant exists, then some hole has evaporated, so the universe is older than the evaporation time at the `macroscopic` floor. That floor (10⁶ m_P) is a modelling assumption. The tunnelling claim enters only through "remnants exist, so something evaporated." Both parts use the wild content trivially. This is a restatement plus arithmetic.
- **NOVELTY = KNOWN.** Rovelli and Vidotto themselves estimate the number density: a local dark-matter density of about 0.01 M_⊙/pc³ means roughly one Planck-scale white hole per 10,000 km³ (arXiv 1804.04147). Barrau's critique (arXiv 2101.01949) and a 2025 paper (arXiv 2506.03334) also give the number density that Planck-mass relics would need. Requiring the universe to be older than the evaporation time of the progenitor holes is the standard premise of all PBH-remnant dark-matter scenarios, which set formation mass so that evaporation finishes by reheating or by today.
- **Verdict:** Not worth keeping. It is a trivial, generic density-over-mass bound that holds for any Planck-relic dark matter, and the order of magnitude is already in the source papers.
- **Searches:** I ran one: "Rovelli Vidotto white hole remnants dark matter number density cubic kilometers Planck mass".

Sources:
- [Rovelli & Vidotto, White-hole dark matter and the origin of past low-entropy (1804.04147)](https://arxiv.org/pdf/1804.04147v2)
- [Rovelli & Vidotto, Small black/white hole stability and dark matter (1805.03872)](https://arxiv.org/abs/1805.03872v2)
- [Barrau, Closer look at white hole remnants (2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [Could Planck Star Remnants be Dark Matter? (2506.03334)](https://arxiv.org/pdf/2506.03334)
- [Black Hole Remnants and Dark Matter (gr-qc/0205106)](https://arxiv.org/pdf/gr-qc/0205106)
