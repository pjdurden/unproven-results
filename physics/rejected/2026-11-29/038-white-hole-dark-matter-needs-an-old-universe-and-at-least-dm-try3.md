# White-hole dark matter needs an old universe and at least ρ_DM/(1000 m_P) evaporated holes per unit volume

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-an-old-universe-and-at-least-dm-try3.lean](038-white-hole-dark-matter-needs-an-old-universe-and-at-least-dm-try3.lean)

## Result
Suppose white-hole remnants make up a non-negligible part of the dark matter. Then two things must hold.

1. **Age bound.** The universe must be older than 5120 π · 10^18 Planck times:
   t_univ > 5120 π · 10^18 t_P.
   The hypothesis never mentions the age of the universe. The bound comes from combining three facts:
   - remnants exist only after a hole has fully evaporated;
   - a hole that starts out macroscopic needs at least 5120 π · 10^18 t_P to evaporate;
   - remnants must carry at least 1% of a strictly positive dark-matter density, so at least one hole must already have evaporated.
2. **Number-density bound.** Let N_evap be the present number density of black holes that have already evaporated. Then
   ρ_DM ≤ 1000 m_P N_evap,
   so N_evap ≥ ρ_DM / (1000 m_P). Each remnant weighs at most 10 m_P. The dark matter therefore has to be made of a very large number of objects, about ρ_DM/m_P per unit volume rather than a few heavy ones. Every one of them has to come from a hole that has already finished evaporating.

## How it follows from the hypothesis
1. **A bound for each species.** Take any species whose term counts in ρ_rem. That species has evaporated, so the hypothesis gives it a remnant mass of at most 10 m_P. Its term n_i M_i is then at most 10 m_P n_i. Every other term is 0, which is at most 10 m_P times a nonnegative number. Adding these up over all species gives ρ_rem ≤ 10 m_P N_evap (lemma `rhoRem_le`).
2. **Number-density bound.** The hypothesis gives ρ_DM/100 ≤ ρ_rem. Combined with step 1, this gives ρ_DM ≤ 1000 m_P N_evap.
3. **Age bound, set-up.** Suppose instead that t_univ ≤ 5120 π · 10^18 t_P. Every species starts with m0 ≥ 10^6 m_P, so m0/m_P ≥ 10^6 and (m0/m_P)^3 ≥ 10^18. Its evaporation time is therefore at least 5120 π · 10^18 t_P, which is at least t_univ. So no species has evaporated.
4. **Age bound, contradiction.** If no species has evaporated, every term of ρ_rem is 0 and ρ_rem = 0. But ρ_rem ≥ ρ_DM/100 > 0. This contradiction gives t_univ > 5120 π · 10^18 t_P.

## Why the hypothesis is needed
Take a world with no primordial-hole species at all (n = 0), with ρ_DM = 1 and m_P = 1. There N_evap = 0, so the number-density bound would say 1 ≤ 0, which is false.

Without the hypothesis, nothing ties the dark matter to evaporated holes. The dark matter can be anything, and nothing forces any hole to have evaporated. The age bound also fails in any young world without remnant dark matter.

```lean
open Classical in
/-- Present number density of primordial holes that have already finished
Hawking evaporation. -/
def World.evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The universe is older than the minimal evaporation time of a macroscopic
hole, and the dark-matter density is bounded by 1000 Planck masses times the
number density of already-evaporated holes. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * w.evapNumDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I recommend not keeping this.

**MATCH.** The English correctly states both parts of Result:
- the age bound, t_univ > 5120π·10^18 t_P;
- the number-density bound, ρ_DM ≤ 1000 m_P N_evap.

Some lines in the English are only interpretation: "a very large number of objects" and "every one of them has to come from a hole that has already finished evaporating." They do not claim more than Result says.

**FROM_WILD.** Result does not use the wild parts of the hypothesis: tunnelling, white holes, huge interiors, the m^4 lifetime, darkness. It only uses two bounds the formalization added. One is remnant mass ≤ 10 m_P. The other is that remnants carry at least 1% of the dark matter.
- **Number-density bound.** Objects of mass ≤ 10 m_P carry ≥ 1% of ρ_DM, so there are at least ρ_DM/(1000 m_P) of them per unit volume. That is arithmetic. The constants 10 and 1% come from the formalization's own choices, not from physics. Any Planck-mass relic would give the same bound: Hawking remnants, Planck-mass relics in general, or MacGibbon remnants. White holes play no part.
- **Age bound.** The world model already assumes holes start at ≥ 10^6 m_P and evaporate in 5120π t_P (m/m_P)^3. Add "at least one hole has evaporated" and the bound follows at once. It is just the evaporation formula evaluated at the smallest allowed mass, so it is a consequence of the modelling assumptions.

The "why the hypothesis is needed" example (n = 0, so N_evap = 0) only shows that the 1% conjunct is used. That conjunct is decorative bookkeeping.

**NOVELTY.** One search: Rovelli–Vidotto white-hole remnant dark matter, number density.
- Rovelli and Vidotto already give this number density in their 2018 essay (arXiv:1804.04147): a local density of about 0.01 M☉/pc³ means roughly one Planck-scale white hole per 10^4 km³. That is ρ_DM/m_P, the same content as the Lean bound up to its arbitrary factor of 1000.
- The same essay derives white-hole formation from primordial holes that have already evaporated, with the τ ~ m^4 lifetime. Requiring evaporation before today, which is what the age bound encodes, is standard there.
- Later work (arXiv:2101.01949) examines the remnant-density and formation constraints in more detail and is critical of the scenario.

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v2)
- [Small black/white hole stability and dark matter (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872v2)
- [Closer look at white hole remnants (arXiv:2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [Planck stars, White Holes, Remnants and Planck-mass quasi-particles (arXiv:2407.09584)](https://arxiv.org/html/2407.09584v4)
