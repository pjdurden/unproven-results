# White-hole dark matter implies a minimum cosmic age and progenitors carrying 1000 times today's dark-matter density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-implies-a-minimum-cosmic-age-and-prog-try1.lean](038-white-hole-dark-matter-implies-a-minimum-cosmic-age-and-prog-try1.lean)

## Result
In any world where the hypothesis holds, two things follow.

1. **Minimum cosmic age.** The universe is older than 5120 π · 10^18 Planck times, which is about 1.6 × 10^22 t_P.
2. **Progenitor mass budget.** Take the black holes that have already finished evaporating. Their combined initial mass, weighted by today's number density, is at least 1000 times the observed dark-matter density.

In other words, the holes that became the remnants had to radiate away at least 999 times the present dark-matter mass density in Hawking radiation.

## How it follows from the hypothesis
1. **Termwise bound.** Take any species counted in the remnant density. It has evaporated, so the hypothesis gives remMass ≤ 10 m_P. The macroscopic assumption gives 10^6 m_P ≤ m0. Together these give 10^5 · remMass ≤ m0. Multiplying by numDens ≥ 0 bounds each term of 10^5 · rhoRem by the matching term of the progenitor density. Terms not counted in rhoRem contribute 0 ≤ numDens · m0. Summing gives 10^5 · rhoRem ≤ progenitorDens.
2. **Progenitor bound.** The hypothesis says rhoDM/100 ≤ rhoRem. Combined with step 1, this gives 1000 · rhoDM ≤ progenitorDens.
3. **Some species has evaporated.** Since rhoDM > 0, we have rhoRem > 0. If no species had evaporated, every term of rhoRem would vanish and rhoRem would be 0. So some species i has evaporated, which means evapTime i < tUniv.
4. **Age bound.** From 10^6 m_P ≤ m0 i we get (m0 i / m_P)^3 ≥ 10^18. So evapTime i ≥ 5120 π · 10^18 · t_P, and this is less than tUniv.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any hole to have evaporated, and nothing ties dark matter to the mass of evaporated holes. A world with tUniv = 1 Planck time has no evaporated species at all, so both conclusions fail. The `needs` theorem uses such a world (wNo with its age set to 1) and shows the age bound fails there. The age bound comes entirely from "remnants are a non-negligible part of dark matter", combined with the fact that only finished evaporations make remnants. The factor 1000 comes from the Planck-scale cap on remnant mass set against the macroscopic starting mass.

```lean
open Classical in
/-- Present-day density of initial (formation) mass carried by the species
that have already finished evaporating. -/
def World.progenitorDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i * w.m0 i else 0

def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  1000 * w.rhoDM ≤ w.progenitorDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The two English claims match Result. 5120π·10^18 t_P ≈ 1.6×10^22 t_P, and progenitorDens ≥ 1000·rhoDM. One extra line, "radiated away at least 999× the DM density in Hawking radiation", is not in Result. It does follow (progenitorDens − rhoRem ≥ 1000ρ − ρ), so it is a gloss, not an overclaim. The quantity behind it is unphysical, though: present-day numDens × *initial* mass. It ignores the redshift of the radiated energy, so calling it a "budget" is misleading. The `needs` theorem the English mentions is not shown.

**From wild.** The result does not rest on the wild part. Nothing about white holes is used: not the tunnelling, the huge interior volume, the long lifetime, or the darkness. The proof uses only:
- **The age bound** is close to circular. rhoRem is *defined* to count only species that have evaporated, and the hypothesis forces rhoRem > 0. So the hypothesis gives "something evaporated", and the standard evaporation law combined with the modelling choice m0 ≥ 10^6 m_P gives the age floor. The 10^18 is simply (10^6)^3 from that modelling choice.
- **The 1000× bound** is arithmetic on numbers the formalizer chose: 10^6 (modelling floor) ÷ 10 (remnant mass cap) × 1/100 (the 1% threshold written into the formalization) = 1000. Change any of these conventions and the "result" changes. Any Planck-mass relic would give the same bound, whatever its nature: a stable remnant, a MacGibbon relic, and so on.

**Novelty.** Relic dark matter density being suppressed by m_Pl/M relative to the progenitor PBH density is textbook PBH-relic physics. It goes back to MacGibbon (1987) and Carr et al., who treat relics of mass κ m_Pl. That PBHs lighter than about 10^15 g must already have evaporated is also standard. Sources: [Carr et al. 0912.5297](https://arxiv.org/pdf/0912.5297), [Carr et al. 2002.12778](https://arxiv.org/pdf/2002.12778), [Planck constraint on relic PBHs 1612.07738](https://arxiv.org/pdf/1612.07738), [2506.16154](https://arxiv.org/pdf/2506.16154), [Carr, Kühnel, Sandstad 1607.06077](https://arxiv.org/pdf/1607.06077). Search used: "Planck mass relics evaporating primordial black holes dark matter initial mass fraction constraint relic density m_Pl/M".

**Verdict:** don't keep it. It is unit bookkeeping on parameters set by convention, and the wild hypothesis contributes nothing.
