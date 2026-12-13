# White-hole dark matter forces a cosmic age floor and a Hawking-radiation output of at least 999 times the dark-matter density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-forces-a-cosmic-age-floor-and-a-hawki-try3.lean](038-white-hole-dark-matter-forces-a-cosmic-age-floor-and-a-hawki-try3.lean)

## Result
Suppose the dark matter is, in some or all part, Planck-mass white-hole remnants of evaporated primordial black holes. Then two things follow:

1. **Age floor.** The universe must be older than 5120 π · 10^18 Planck times. At least one macroscopic hole must already have finished evaporating. A hole of at least 10^6 Planck masses needs at least that long to evaporate.
2. **Radiation output.** Take the surviving remnant population and count the mass each progenitor hole lost to Hawking radiation (m0 minus remnant mass). Weight it by today's number density. The total is at least 999 times the observed dark-matter density.

The second point is a real budget statement. A remnant keeps at most 10 m_P out of at least 10^6 m_P. So each unit of dark matter stored in remnants was paid for by about 10^5 units of mass radiated away. Because remnants are at least 1% of the dark matter, the radiated total is at least 999 ρ_DM. Any cosmology that uses this scenario has to absorb that much Hawking radiation.

## How it follows from the hypothesis
1. **Term-by-term budget (`radiated_ge`).** For each species that counts toward ρ_rem, the hypothesis gives remMass ≤ 10 m_P. The `macroscopic` assumption gives m0 ≥ 10^6 m_P ≥ 10^5 · remMass. So numDens·(m0 − remMass) ≥ 99999 · numDens·remMass. Summing over species gives radiated ≥ 99999 ρ_rem.
2. **Dark-matter share.** The hypothesis gives ρ_rem ≥ ρ_DM/100. So radiated ≥ 999.99 ρ_DM ≥ 999 ρ_DM.
3. **Some hole has evaporated (`exists_evap`).** Suppose no species with index below n has evaporated. Then every term in ρ_rem is zero, so ρ_rem = 0. That contradicts ρ_rem ≥ ρ_DM/100 > 0.
4. **Age floor.** For that species, m0/m_P ≥ 10^6, so t_evap = 5120 π t_P (m0/m_P)^3 ≥ 5120 π · 10^18 t_P. Evaporation means t_evap < t_Univ.

## Why the hypothesis is needed
In the world `wNo`, the evaporated holes leave no remnant (fate = noRemnant). The dark matter there is entirely other components. Both the remnant density and the radiated-mass total are 0, so the claim 999 ρ_DM ≤ radiated fails. The bound comes only from the wild claim that dark matter is made of remnants carrying at most 10 Planck masses each.

```lean
open Classical in
/-- Mass per unit volume (at today's number densities) that the progenitors of
the surviving white-hole remnants lost to Hawking radiation. -/
def World.radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The universe is older than 5120 π 10^18 Planck times, and the progenitors
of the remnants radiated at least 999 times the dark-matter density. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧ 999 * w.rhoDM ≤ w.radiated
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formulas themselves are described correctly: t_Univ > 5120π·10^18 t_P, and 999 ρ_DM ≤ Σ n_i(m0_i − remMass_i), counted only over surviving remnants and weighted by today's number densities. The English goes further than that in two places.
  - It calls the result "a real budget statement" and says "any cosmology that uses this scenario has to absorb that much Hawking radiation". The quantity `radiated` multiplies the mass lost at evaporation by today's number density. That is not a radiation energy density at any time: the radiation redshifts after emission, and the holes diluted between emission and today. So the result is a mass-ratio bookkeeping number, not a physical radiation budget.
  - The headline "Hawking-radiation output of at least 999 times the dark-matter density" makes the same overreach.
  - The rule says answer NO when unsure, so NO.
- **FROM_WILD.** Both parts are arithmetic on thresholds that were chosen by hand.
  - **Radiation bound.** The hypothesis caps remnant mass at 10 m_P. The `macroscopic` modelling assumption sets m0 ≥ 10^6 m_P, so each remnant lost at least 99999 times its own mass. The hypothesis also requires remnants to be at least 1% of the dark matter, which gives 99999/100 ≥ 999. The number 999 comes from the 10^6 assumption, the factor of 10 and the 1% cut. None of these is Rovelli–Vidotto physics.
  - **Age floor.** This needs only that some species has evaporated, which follows from ρ_rem > 0. Then the evaporation-time formula applies to the 10^6 bound, which is again a modelling assumption.
  - The wild content is the tunnelling into a white hole and the large interior. The long lifetime, the large volume, the zero cross-section and the white-hole fate itself play no part beyond counting which species enter the sum. Any "Planck-mass relic of an evaporated macroscopic primordial black hole" scenario (MacGibbon 1987, or relics from a generalised uncertainty principle) gives the same result. The "wild" part is therefore only decorative.
- **NOVELTY.** That a Planck relic keeps almost none of a macroscopic primordial hole's mass is immediate and well established. So is the requirement that such holes evaporated before today, meaning initial mass below about 5×10^14 g, and the resulting relic-abundance limits on initial mass. Sources: MacGibbon (1987); Carr et al. arXiv:1607.06077 (relic constraints that depend on reheating and inflation); Profumo arXiv:2405.00546 (a review of Planck relics as dark matter, including the ~5.1×10^14 g evaporation cutoff); arXiv:2506.03334 (Planck-star remnants as dark matter). Rovelli and Vidotto's own paper, arXiv:1805.03872, already discusses which formation masses and epochs are needed.
- **Verdict: discard.** It restates "Planck-mass remnants of much heavier holes" as a ratio inequality, the constants are artefacts of the chosen thresholds, and the "budget" reading is physically wrong.

Sources:
- [Profumo, arXiv:2405.00546](https://arxiv.org/html/2405.00546v1)
- [Carr et al., arXiv:1607.06077](https://arxiv.org/pdf/1607.06077)
- [MacGibbon, Nature 329, 308 (1987)](https://www.nature.com/articles/329308a0.pdf)
- [arXiv:2506.03334](https://export.arxiv.org/pdf/2506.03334)
- [Carr et al., arXiv:0912.5297](https://arxiv.org/pdf/0912.5297)
- [Rovelli & Vidotto, arXiv:1805.03872](https://arxiv.org/abs/1805.03872)
