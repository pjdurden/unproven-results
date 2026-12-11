# White-hole dark matter requires progenitor holes with at least 1000 times today's dark-matter density, and a universe older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-requires-progenitor-holes-with-at-lea-try2.lean](038-white-hole-dark-matter-requires-progenitor-holes-with-at-lea-try2.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two things follow.

1. **Progenitor mass.** Take every species that has finished evaporating and add up its formation mass, counted at its present comoving number density. This total is at least 1000 times the observed dark-matter density. So at least 99.9% of the progenitor mass went into Hawking radiation. The evaporation history must have released energy equal to roughly a thousand times today's dark matter (comoving, before redshift).
2. **Age.** The universe must be older than 5120π·10^18 t_P, about 1.6·10^22 Planck times. Remnant dark matter of this kind cannot exist at any earlier epoch.

## How it follows from the hypothesis
1. **Evaporation-time floor (`evap_lb`).** Every hole is macroscopic, so m0/m_P ≥ 10^6. Cubing and using the Hawking law gives t_evap ≥ 5120π t_P·10^18 for every species.
2. **The universe is old enough (`age_lb`).** Suppose instead that t_Univ ≤ 5120π·10^18 t_P. By step 1, no species has evaporated, so every term in the remnant density is zero and ρ_rem = 0. But the hypothesis says ρ_DM/100 ≤ ρ_rem and ρ_DM > 0, which is a contradiction.
3. **Term-by-term mass comparison (`prog_ge`).** Take a species whose surviving white-hole remnant is counted in ρ_rem. That species has evaporated, so the hypothesis caps its remnant mass at 10 m_P. Then 10^5·remMass ≤ 10^6 m_P ≤ m0. Multiplying by the number density n_i ≥ 0 gives 10^5·n_i·remMass ≤ n_i·m0. Species not counted in ρ_rem contribute 0 on the left and a non-negative amount on the right. Summing over all species gives 10^5·ρ_rem ≤ ρ_prog.
4. **Putting it together (`main`).** Combine step 3 with the 1% clause ρ_DM/100 ≤ ρ_rem: 1000·ρ_DM = 10^5·(ρ_DM/100) ≤ 10^5·ρ_rem ≤ ρ_prog. Together with step 2, this is the Result.

## Why the hypothesis is needed
Without the white-hole claim, nothing forces any primordial hole to exist or to have evaporated. Take a world with no primordial species, a dark-matter density of 1 made entirely of other components, and an age of one Planck time. Its progenitor density is 0, which is less than 1000·ρ_DM, and it is younger than 5120π·10^18 t_P. So the Result fails there. Both conclusions come from the claim that a non-negligible share of dark matter consists of Planck-mass remnants of evaporated holes. That claim makes evaporation have already happened, and it makes the remnants tiny compared with their macroscopic progenitors.

```lean
open Classical in
/-- Present comoving density of formation mass of all species that have
finished evaporating (progenitor mass density). -/
def World.progDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * w.m0 i else 0

/-- Progenitor holes carried at least 1000 times today's dark-matter density,
and the universe is older than 5120 π 10^18 Planck times. -/
def Result (w : World) : Prop :=
  1000 * w.rhoDM ≤ w.progDens ∧
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: don't keep it.** The Result is mass bookkeeping that holds for any Planck-mass relic. Its numbers come from the model's own constants, not from the white-hole physics.

**1. MATCH: NO.** The two formal parts do match the English headline: progDens ≥ 1000·ρ_DM, and t_Univ > 5120π·10^18 t_P. The prose then claims more than Result states:
- "At least 99.9% of the progenitor mass went into Hawking radiation" and "released energy equal to roughly a thousand times today's dark matter" are not in Result. Result says nothing about radiated energy. It also doesn't say evaporation released 1000·ρ_DM; it bounds the formation mass. And the per-hole fraction actually implied by remMass ≤ 10 m_P and m0 ≥ 10^6 m_P is 99.999%, not 99.9%.
- "Remnant dark matter of this kind cannot exist at any earlier epoch" is also extra. Result is a single inequality on the world's t_Univ parameter. It says nothing about the history of the dark-matter content.

**2. FROM_WILD: NO.** The proof uses only three things:
- (a) ρ_rem ≥ ρ_DM/100 > 0, so at least one species has evaporated;
- (b) remMass ≤ 10 m_P;
- (c) the modelling assumption m0 ≥ 10^6 m_P.

The age bound is just (a) plus (c) plus the standard Hawking evaporation law. The factor 1000 is plain arithmetic: 10^6 / 10 × 1/100 = 1000. Both numbers are tunable modelling inputs (the 10^6 floor and the arbitrary 10 m_P cap), so the "1000" is an artefact of those choices, not a physical prediction.

None of the actually wild content is used:
- tunnelling into a white hole,
- the (m0/m_P)^4 lifetime,
- the huge interior volume,
- the zero cross-section.

Replace "white hole" with any stable Planck relic (the MacGibbon 1987 picture) and the same theorem goes through. The fate tag only gates which terms count in the sum; nothing about white holes enters the bound. So the hypothesis is used in a trivial way, and the content is a special case of generic relic bookkeeping.

**3. NOVELTY: KNOWN.** The idea that Planck-mass relics of evaporated primordial black holes could be dark matter, and that this requires a much larger progenitor abundance (constraints on β′ that depend on the relic mass κM_Pl), is textbook material. It goes back to MacGibbon (1987) and runs through the Carr et al. primordial black hole reviews. Rovelli and Vidotto (arXiv:1805.03872) themselves discuss the required primordial black hole masses and abundances. That the population must already have evaporated, which forces t_Univ > t_evap(m_min), is immediate.

Searched: "Planck mass relics primordial black hole evaporation dark matter initial abundance constraint MacGibbon".

Sources:
- [MacGibbon 1987, Nature](https://www.nature.com/articles/329308a0.pdf)
- [Carr et al., New cosmological constraints on PBHs (0912.5297)](https://arxiv.org/pdf/0912.5297)
- [Carr & Kühnel, PBHs as DM: Recent Developments (2006.02838)](https://arxiv.org/pdf/2006.02838)
- [PBHs as Dark Matter (1607.06077)](https://arxiv.org/pdf/1607.06077)
- [Ultra-light PBH relic constraints (2506.16154)](https://arxiv.org/pdf/2506.16154)
- [Rovelli & Vidotto 2018](https://arxiv.org/abs/1805.03872)
