# White-hole dark matter needs a minimum number of remnants and a minimum age for the universe

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-a-minimum-number-of-remnants-an-try1.lean](038-white-hole-dark-matter-needs-a-minimum-number-of-remnants-an-try1.lean)

## Result
If the hypothesis holds, two things follow.

1. **Minimum age.** The universe is older than 5120 π · 10^18 Planck times, which is about 1.6 · 10^22 t_P.
2. **Minimum number density.** Add up the present number densities of all primordial species. That total is at least ρ_DM / (1000 m_P). So the dark matter must be made of a very large number of very light objects: at least one hole for every 1000 Planck masses of dark matter.

## How it follows from the hypothesis
1. **Lemma `evapTime_ge`.** Every hole starts with m0 ≥ 10^6 m_P. So m0/m_P ≥ 10^6 and (m0/m_P)^3 ≥ 10^18. The Hawking law then gives evapTime ≥ 5120 π · 10^18 · t_P for every species.
2. **Lemma `rhoRem_le`.** Each term of the remnant density is nonzero only if that species has evaporated. In that case the hypothesis caps the remnant mass at 10 m_P, so the term is at most 10 m_P × numDens. If the species has not evaporated, the term is 0, which is also at most 10 m_P × numDens. Summing over species gives ρ_rem ≤ 10 m_P Σ numDens.
3. **Number-density bound.** The hypothesis says remnants are at least 1% of the dark matter: ρ_DM/100 ≤ ρ_rem. Together with step 2 this gives ρ_DM ≤ 1000 m_P Σ numDens.
4. **Age bound, by contradiction.** Suppose t_Univ ≤ 5120 π · 10^18 t_P. By step 1, no species has finished evaporating, so every term of ρ_rem is zero and ρ_rem = 0. But ρ_rem ≥ ρ_DM/100 > 0, a contradiction.

## Why the hypothesis is needed
On its own, the structure `World` does not tie the dark-matter density to the hole population or to the age of the universe. Take the world `wNo` and set the number of species to 0. That world has ρ_DM = 1 and no holes at all, so the second part of the Result fails.

The Result uses two parts of the hypothesis:
- Remnants make up a non-negligible share of the dark matter. This forces at least one species to have evaporated.
- Remnants have Planck-scale mass. This turns a mass density into a count of objects.

```lean
/-- Remnant dark matter forces the universe to be old enough for 10^6-Planck-mass
holes to have evaporated, and forces at least rhoDM/(1000 mP) primordial holes
per unit volume. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * ∑ i ∈ Finset.range w.n, w.numDens i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**MATCH.** The English matches Result.
- 5120π·10^18 t_P is about 1.6·10^22 t_P, as claimed.
- The density bound is ρ_DM ≤ 1000·m_P·Σ numDens over all species, including those that have not evaporated. The English describes it correctly as a sum over all primordial species.
- One small overreach: the line "the dark matter must be made of a very large number of very light objects" goes slightly beyond Result. Result only bounds how many holes there are. It does not say what the rest of the dark matter is made of.

**FROM_WILD: NO.** Both parts follow from bookkeeping, not from the physics of tunnelling into a white hole.
- **Density bound.** This is just mass density ÷ maximum object mass = minimum number density. The factor 1000 = 10 × 100 comes from two arbitrary choices in the formalisation: the 10 m_P cap on remnant mass and the 1% floor on the remnant share. Swap white holes for any dark relic of Planck mass (a stable Planck-mass remnant, a heavy particle) and the same bound holds. None of the distinctive content is used: the white-hole fate, the tunnelling, the huge interior volume, the m^4 lifetime, the zero cross-section. Two of the hypothesis's conjuncts do appear: "remnants are at least 1% of the dark matter", which forces ρ_rem > 0, and "remnant mass is at most 10 m_P".
- **Age bound.** It comes from the `macroscopic` modelling assumption (m0 ≥ 10^6 m_P) plus the plain Hawking evaporation law. The hypothesis only adds "something has evaporated", which any model of evaporation remnants would supply.
- **Physically empty.** 1.6·10^22 t_P is about 9·10^-22 s. The real universe is about 8·10^60 t_P old, so the age bound says nothing.

**NOVELTY: KNOWN.** The number-density point is already stated in the source literature. Rovelli and Vidotto (arXiv:1804.04147) estimate about one Planck-scale white hole per 10,000 km³ from the local dark-matter density. That is the same ρ/m_P calculation with real numbers instead of a 1000·m_P bound. The Planck-mass relic counting argument is also old: Chen and Adler (gr-qc/0205106) study the number density of black-hole remnants as dark matter. Barrau (arXiv:2101.01949) adds inflation limits on remnant density. Search used: "Rovelli Vidotto white hole remnants dark matter number density Planck mass per cubic kilometer".

Sources:
- [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147](https://arxiv.org/pdf/1804.04147)
- [arXiv:2101.01949](https://arxiv.org/pdf/2101.01949v1)
- [arXiv:2207.06978](https://pdf.arxiv.org/pdf/2207.06978)
- [gr-qc/0205106](https://arxiv.org/pdf/gr-qc/0205106)
