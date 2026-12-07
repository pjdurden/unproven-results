# White-hole remnant dark matter requires an old universe and a minimum number of evaporated holes

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [038-white-hole-remnant-dark-matter-requires-an-old-universe-and-try1.lean](038-white-hole-remnant-dark-matter-requires-an-old-universe-and-try1.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two quantitative limits follow:

1. **Age limit.** The universe today is older than 5120 π · 10^18 Planck times, which is about 10^22 t_P. In other words, at least one primordial population must already have finished evaporating.
2. **Count limit.** Add up the present number densities of all species that have finished evaporating. This total is at least ρ_DM / (1000 m_P). Each remnant is Planck-sized, so dark matter made of them needs an enormous number of objects: about one per 1000 Planck masses of dark matter.

## How it follows from the hypothesis
1. **Evaporation time has a floor.** Every primordial hole has m0 ≥ 10^6 m_P. So m0/m_P ≥ 10^6, and cubing gives (m0/m_P)^3 ≥ 10^18. Feeding this into the evaporation law gives t_evap ≥ 5120 π · 10^18 t_P (lemma `evap_lb`).
2. **Each remnant term is bounded.** Every term in the sum defining ρ_rem is at most 10 m_P times that species' evaporated number density:
   - If a species contributes a term, it has evaporated. The hypothesis then gives remMass ≤ 10 m_P, so numDens · remMass ≤ 10 m_P · numDens.
   - Otherwise the term is 0, which is no larger than the nonnegative right-hand side.
3. **Count limit.** Summing step 2 over all species gives ρ_rem ≤ 10 m_P · N_evap. The hypothesis says ρ_DM/100 ≤ ρ_rem. Combining the two gives ρ_DM ≤ 1000 m_P · N_evap.
4. **Age limit, by contradiction.** Suppose t_univ ≤ 5120 π · 10^18 t_P. By step 1, no species has evaporated yet. Then every term of ρ_rem is 0, so ρ_rem = 0. But ρ_rem ≥ ρ_DM/100 > 0, which is a contradiction.

## Why the hypothesis is needed
Without the hypothesis, nothing ties dark matter to evaporated holes. Take a world with no primordial species at all (n = 0). Its dark-matter density is positive, but no species has evaporated, so the evaporated number density is 0. The bound ρ_DM ≤ 1000 m_P · N_evap therefore fails. The theorem `needs` proves this.

```lean
open Classical in
/-- Total present number density of species that have finished evaporating. -/
def evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The universe is older than the shortest possible primordial-hole evaporation
time, and evaporated holes are numerous enough to carry the dark matter at
Planck-scale mass each: at least rhoDM / (1000 m_P) per unit volume. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * evapNumDens w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.**
- The two numbered claims match the two parts of `Result`: t_univ > 5120π·10^18 t_P, and ρ_DM ≤ 1000 m_P · N_evap.
- The English adds things `Result` does not say. "In other words, at least one primordial population must already have finished evaporating" is not the same as the first part of `Result`. That part only bounds t_univ. It says nothing about any species having evaporated. The existence claim only comes out of the hypothesis through ρ_rem > 0.
- "About one per 1000 Planck masses" turns a one-sided lower bound into an estimate.
- The English cites a theorem `needs` that is not in the material shown.
- Because the English claims more than `Result` states, the answer is NO.

**FROM_WILD: NO.** The result is bookkeeping, not physics.
- The count limit uses only two parts of the hypothesis: remnant mass ≤ 10 m_P, and remnants are ≥1% of ρ_DM. With those, N ≥ ρ/(1000 m_P) is just division. The definition of `rhoRem` only counts species that have evaporated, so the link to N_evap comes from the definition.
- The age limit follows from the modelling assumption m0 ≥ 10^6 m_P together with "something has evaporated". That second part is again forced by how `rhoRem` is defined.
- None of the wild content is used: the tunnelling to white holes, the (m0/m_P)^4 lifetime, the huge interior volume, the zero cross-section, and the information storage.
- The same theorem holds for any Planck-mass remnant that makes up ≥1% of dark matter, including stable Hawking remnants with no white hole at all. It is an instantiated special case of "dark matter made of Planck-mass objects has number density ~ρ_DM/m_P".

**NOVELTY: KNOWN.**
- Rovelli and Vidotto give the number-density estimate themselves: local dark-matter density of order 0.01 solar masses per cubic parsec corresponds to roughly one Planck-scale white hole per 10,000 km³ ([1805.03872](https://arxiv.org/abs/1805.03872v2), [1804.04147](https://arxiv.org/abs/1804.04147)).
- The requirement that the holes must already have evaporated is the premise of the scenario. The companion paper has the holes forming around reheating and finishing evaporation before today.
- A later critique, "Closer look at white hole remnants" ([2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949)), argues that inflation puts drastic constraints on the present remnant density. Rovelli's 2024 review ([2407.09584](https://arxiv.org/abs/2407.09584)) covers the same Planck-mass remnant dark-matter scenario.
- Search used: "Rovelli Vidotto white hole remnants dark matter number density Planck mass remnants…".

**Verdict:** not worth keeping. It is a trivial unit-conversion consequence of "Planck-mass remnants are dark matter", and the white-hole part of the hypothesis plays no role.
