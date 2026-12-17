# Remnant dark matter needs a large population of already-evaporated holes and a minimum cosmic age

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [038-remnant-dark-matter-needs-a-large-population-of-already-evap-try1.lean](038-remnant-dark-matter-needs-a-large-population-of-already-evap-try1.lean)

## Result
Assume a world where remnant dark matter works as the hypothesis says. Then two things hold:
1. The universe is older than 5120 π · 10^18 Planck times.
2. Count only the primordial species that have already finished evaporating. Their total present number density is at least ρ_DM / (1000 m_P).

So the dark matter must come from a huge number of evaporated holes: at least one per thousand Planck masses of dark matter. These holes must also have finished evaporating, which takes a minimum amount of cosmic time.

## How it follows from the hypothesis
1. **Each remnant is light.** Under the hypothesis, every evaporated species leaves a remnant of mass at most 10 m_P. Each term n_i · M_i in ρ_rem is therefore at most 10 m_P n_i. Terms for species that have not evaporated are 0. So ρ_rem ≤ 10 m_P · S, where S is the summed number density of evaporated species (`rhoRem_le`).
2. **At least one species has evaporated.** The hypothesis gives ρ_rem ≥ ρ_DM/100 > 0. If no species had evaporated, S would be 0, and step 1 would give ρ_rem ≤ 0, a contradiction (`exists_evap`).
3. **Minimum age.** For that evaporated species, 5120 π t_P (m0/m_P)^3 < t_univ. The modelling assumption m0 ≥ 10^6 m_P gives (m0/m_P)^3 ≥ 10^18. So t_univ > 5120 π · 10^18 t_P (`age_bound`).
4. **Number-density bound.** Combine ρ_DM/100 ≤ ρ_rem with step 1. This gives ρ_DM/100 ≤ 10 m_P S, which rearranges to ρ_DM/(1000 m_P) ≤ S (`main`).

## Why the hypothesis is needed
Without the hypothesis, a world can have no evaporated species at all, for example a world with no primordial species. Then S = 0 while ρ_DM/(1000 m_P) > 0, so the Result fails (`needs`). The bound comes from two parts of the hypothesis together: Planck-mass remnants and a remnant share of dark matter of at least 1%.

```lean
open Classical in
/-- Present total number density of primordial species that have already
finished Hawking evaporation. -/
def evapDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM / (1000 * w.mP) ≤ evapDens w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claims the same two things as `Result`: t_univ > 5120π·10^18 t_P, and the summed number density of evaporated species is at least ρ_DM/(1000 m_P). The phrase "at least one per thousand Planck masses of dark matter" says the same thing as the inequality. Calling it a "huge number" adds commentary but no extra claim.
- **FROM_WILD:** The bound uses only two numbers that the Lean encoding chose: remnant mass at most 10 m_P, and a remnant share of dark matter of at least 1%. Clause 2 then reduces to one line of arithmetic: if at least 1% of a density comes from objects no heavier than 10 m_P, there must be at least ρ/(1000 m_P) of them. The wild parts of the hypothesis play no role in the proof: tunnelling into white holes, huge interiors, m⁴ lifetimes, zero cross-section. Any Planck-mass relic would give the same bound, so would any light dark-matter particle of mass at most 10 m_P. Clause 1 comes from the modelling assumption m0 ≥ 10^6 m_P together with the standard Hawking evaporation time; the hypothesis only supplies the fact that at least one species has evaporated. In short, the hypothesis is used only as bookkeeping, and the constants 1000 and 10^18 come from encoding choices, not from physics.
- **NOVELTY:** The Rovelli–Vidotto essay already turns the local dark-matter density into a remnant number density of about one Planck-scale white hole per 10,000 km³. It also states the m³ evaporation and m⁴ white-hole lifetime scalings, and that the holes must evaporate within the age of the universe. The 2021 critique (arXiv 2101.01949) treats the density and formation constraints more carefully than this result does. Searched for: "Rovelli Vidotto white hole remnants dark matter number density Planck mass primordial black holes evaporated".
- **Verdict:** Not worth keeping. It restates density ÷ mass = number using constants chosen in the encoding, plus an age bound that comes from the modelling assumption.

Sources:
- [arXiv 1804.04147 – White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
- [arXiv 1805.03872](https://arxiv.org/abs/1805.03872v2)
- [arXiv 2101.01949 – Closer look at white hole remnants](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [arXiv 2407.09584 – Rovelli review](https://arxiv.org/abs/2407.09584)
