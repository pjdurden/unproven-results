# White-hole dark matter needs Hawking radiation of at least 999 times the dark-matter density and a universe older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-hawking-radiation-of-at-least-9-try3.lean](038-white-hole-dark-matter-needs-hawking-radiation-of-at-least-9-try3.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two things follow.

1. **Radiation budget.** Take every species that has finished evaporating. Count the mass each of its holes radiated away, m0 − remMass, weighted by the present number density. This total is at least 999 times the observed dark-matter density.
2. **Minimum cosmic age.** The universe is older than 5120 π · 10^18 Planck times.

In short, dark matter made of Planck-mass relics implies a past Hawking-radiation epoch that released about a thousand times more energy than all of today's dark matter. Counted before redshift, the bound is ρ_rad ≥ 999 ρ_DM. It also implies a lower bound on the age of the universe that comes from dark matter alone.

## How it follows from the hypothesis
1. **Each remnant term is tiny compared with its radiation term (`rad_ge`).** Take a species i < n that has evaporated. The hypothesis says it became a surviving white hole with remMass ≤ 10 m_P. The `macroscopic` assumption gives m0 ≥ 10^6 m_P ≥ 10^5 remMass. So numDens·(m0 − remMass) ≥ 99999·numDens·remMass. If the species has not evaporated, both terms are 0.
2. **Sum over species.** Adding these term-by-term bounds gives radiated ≥ 99999·ρ_rem.
3. **Use the 1% clause.** It gives ρ_rem ≥ ρ_DM/100. So radiated ≥ 999.99·ρ_DM, which is at least 999·ρ_DM because ρ_DM > 0.
4. **Age bound, by contradiction.** Suppose t_univ ≤ 5120 π t_P·10^18. Every species has m0/m_P ≥ 10^6, so (m0/m_P)^3 ≥ 10^18 and t_evap ≥ 5120 π t_P·10^18 ≥ t_univ. So no species has evaporated, every term of ρ_rem is 0, and ρ_rem = 0.
5. **Contradiction.** The 1% clause then gives 0 < ρ_DM/100 ≤ 0.

## Why the hypothesis is needed
Without the hypothesis, nothing ties dark matter to evaporated holes. Consider a world with no primordial species at all: radiated = 0 while ρ_DM = 1, and the universe is 1 Planck time old. Both parts of the Result fail there. Each part relies on the wild content:
- Part 1 relies on Planck-mass remnants (remMass ≤ 10 m_P) plus the remnant share of dark matter.
- Part 2 relies on dark matter actually having to come from holes that have already evaporated.

```lean
open Classical in
/-- Total mass radiated away by Hawking evaporation, per unit volume (counted
with present number densities), by all species that have finished
evaporating: each hole loses its initial mass minus its end-state mass. -/
def World.radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

def Result (w : World) : Prop :=
  999 * w.rhoDM ≤ w.radiated ∧ 5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The two numbered statements match `Result`. The English also says the remnants released "about a thousand times more energy than all of today's dark matter" and that this is a bound "from dark matter alone". `radiated` doesn't support either claim. It is m0 − remMass times the *present* number density, a comoving bookkeeping number, not radiated energy. Nothing about the radiation's history, redshift or energy release is modelled. The "age bound from dark matter alone" is also misleading. It comes from the `macroscopic` floor of 10^6 m_P together with the formula t_evap = 5120π t_P (m/m_P)^3, not from any dark-matter physics. This is a strict test, so the English claims more than `Result` says.

**FROM_WILD.** Both conclusions come from arbitrary modelling numbers, not from the white-hole idea.
- **Part 1.** The 999 is just (10^6 − 10)/10 × 1/100. It comes from the `macroscopic` floor of 10^6, the remMass ≤ 10 m_P cap and the 1% share. Pick a floor of 10^20 and you get a different number. The only physics is that a Planck-mass leftover from a much heavier hole means most of the mass was radiated away. That holds for *any* Planck-mass relic, whatever it is. It doesn't use tunnelling, the huge interior, the long lifetime or the zero cross-section. The bound also ignores that a 10^6 m_P hole evaporates in about 10^-24 s. Real formation masses for relics that end now are around 10^15 g. That would make the bound about 10^19 ρ_DM, so 999 says nothing physical.
- **Part 2.** It says only that some species has evaporated, which is needed for ρ_rem > 0. It is the `macroscopic` floor put through the evaporation-time formula. The age bound of about 1.6×10^22 t_P, roughly 10^-21 s, is trivially true and carries no information.

The wild content is decorative. Any "relics of evaporated PBHs are ≥1% of DM" hypothesis gives the same result.

**NOVELTY.** That Planck-mass relics of evaporated PBHs could be dark matter, and that their initial PBH density must then be huge compared with ρ_DM, has been known since MacGibbon (1987). PBH reviews repeat it as a standard result. Rovelli–Vidotto rely on this earlier work and also suggest a pre-big-bang origin because of this mass mismatch.

Searches: "Planck mass relics evaporating primordial black holes dark matter MacGibbon 1987…"
- MacGibbon, Nature 329, 308 (1987): https://www.nature.com/articles/329308a0.pdf
- Carr et al., "Primordial Black Holes as Dark Matter": https://arxiv.org/pdf/1607.06077
- Carr et al., "Constraints on Primordial Black Holes": https://arxiv.org/pdf/2002.12778
- Recent relic-DM formation constraints: https://web3.arxiv.org/pdf/2509.20533
- Source hypothesis: https://arxiv.org/abs/1805.03872

**Verdict:** don't keep it.
