# Remnant dark matter needs an old universe and a heavy primordial population

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [038-remnant-dark-matter-needs-an-old-universe-and-a-heavy-primor-try3.lean](038-remnant-dark-matter-needs-an-old-universe-and-a-heavy-primor-try3.lean)

## Result
Assume white-hole remnants make up some or all of the dark matter. Then two things follow.

1. **Age.** The universe is older than 5120 π · 10^18 Planck times, about 1.6 · 10^22 t_P. Remnants exist only after evaporation has finished. No hole allowed by the model finishes evaporating sooner than that.
2. **Primordial mass.** Take the species that have already evaporated. Count each at its original formation mass and today's number density. Their combined density is at least 1000 times the observed dark-matter density. So today's dark matter is a leftover of less than 0.1% of a much heavier primordial population. Almost all of that population's mass was radiated away as Hawking radiation.

## How it follows from the hypothesis
1. `ratio_ge`: the `macroscopic` assumption gives m0/m_P ≥ 10^6 for every species.
2. `evap_ge`: cubing this gives a floor for every species: evapTime ≥ 5120 π · 10^18 · t_P.
3. `age_bound`: the hypothesis gives ρ_rem ≥ ρ_DM/100 > 0. Suppose the universe were not older than the floor. Then no species could have evaporated, every term of ρ_rem would be 0, and ρ_rem would be 0. That is a contradiction, so the age bound holds.
4. `key` compares the two sums term by term:
   - A species that contributes to ρ_rem has evaporated. The hypothesis caps its remnant mass at 10 m_P, which is at most m0/10^5. So 10^5 · n · M_rem ≤ n · m0.
   - Every other term is 0 on the left and non-negative on the right.
   - Adding up all terms gives 10^5 · ρ_rem ≤ evapInitDens, the initial mass density of the evaporated holes.
5. `main`: combine step 4 with ρ_DM/100 ≤ ρ_rem. This gives 1000 · ρ_DM ≤ 10^5 · ρ_rem ≤ evapInitDens.

## Why the hypothesis is needed
Without the hypothesis, nothing ties the dark-matter density to holes that have finished evaporating. A universe can then be too young for any hole to have evaporated. `wYoung` is `wNo` with t_univ = 1 t_P, and the age bound fails there. The age bound comes from the hypothesis's demand that a non-negligible share of dark matter consists of objects that exist only after Hawking evaporation is complete. The factor of 1000 comes from combining three clauses of the hypothesis:
- the Planck-scale remnant mass,
- the dark-matter share,
- the fact that remnants come only from evaporated holes.

```lean
open Classical in
/-- Initial (formation) mass density, at today's number density, of all
species that have already finished Hawking evaporating. -/
def evapInitDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * w.m0 i else 0

/-- The universe is older than 5120 π 10^18 Planck times, and the evaporated
primordial holes originally carried at least 1000 times today's dark-matter
density. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  1000 * w.rhoDM ≤ evapInitDens w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The two formal clauses are stated correctly in the English:
- Age: t_univ > 5120π·10^18 t_P ≈ 1.6·10^22 t_P.
- Mass: 1000·ρ_DM ≤ evapInitDens.

The English then says more than `Result` does:
- "Almost all of that population's mass was radiated away as Hawking radiation" is not in `Result`. It comes from the hypothesis's cap on remnant mass.
- "Less than 0.1%" should be "at most 0.1%", since `Result` gives ≤, not <.
- "No hole allowed by the model finishes evaporating sooner" is a fact about the model, not part of `Result`.

`evapInitDens` is also a made-up quantity: today's number density times the formation mass. It is not the density of anything at any epoch, yet the English calls it the "primordial population's" density. Being unsure, I answer NO.

**FROM_WILD.** None of the white-hole content does any work. The proof uses only three things:
- (a) Something counted in ρ_rem exists only for species that have evaporated. That is built into the definition of `rhoRem` itself.
- (b) Each relic weighs at most 10 m_P.
- (c) Relics make up at least 1% of the dark matter.

That is the generic "Planck-mass relics of evaporated PBHs are dark matter" scenario (MacGibbon 1987; Barrow–Copeland–Liddle 1992), with nothing specific to white holes. The tunnelling, the m^4 lifetime, the huge interior volume and the zero cross-section are never used, except for survival to today, which `rhoRem` also filters for.

Both numbers come from arbitrary modelling inputs, not from the physics:
- **Age bound.** It follows entirely from the `macroscopic` cutoff (10^6 m_P) plugged into the Hawking evaporation formula. Change the cutoff and the bound changes. It is also empty against reality: the universe is about 8·10^60 t_P old, roughly 10^38 times the bound.
- **Factor 1000.** It is just 10^6 / 10 / 100, the cutoff divided by the remnant-mass cap divided by the 1% share. The physics content is "a relic is much lighter than the hole it came from, so the parent population was much denser", which is trivial bookkeeping.

**NOVELTY.** It is standard in the PBH-relic literature that Planck-relic dark matter needs a much larger initial PBH mass density, with most of the mass radiated away. That literature gives initial-abundance constraints on β and sets minimum PBH masses for relic domination. Carr et al. note that Planck relics had no constraints at the time, and the 2025 papers work out the formation conditions.

**Verdict:** don't keep it. The hypothesis is used only as "Planck-mass relics ≥ 1% of DM". The numbers come from parameter choices, the age bound is physically empty, and the generic relic version is already known.

Searches: "Planck mass relics evaporated primordial black holes dark matter initial abundance constraint white hole remnants Rovelli Vidotto".

Sources:
- [Comprehensively Constraining Ultra-Light PBHs Through Relic Formation (arXiv 2506.16154)](https://arxiv.org/pdf/2506.16154)
- [Gaussian Planck Relics are Ruled-Out as Dark Matter by LIGO (arXiv 2509.20533)](https://arxiv.org/html/2509.20533v1)
- [New cosmological constraints on primordial black holes (Carr et al., arXiv 0912.5297)](https://arxiv.org/pdf/0912.5297)
- [Constraints on Primordial Black Holes (arXiv 2002.12778)](https://arxiv.org/pdf/2002.12778)
- [PBH relics as DM, NExT talk (CERN Indico)](https://indico.cern.ch/event/1330651/contributions/6040433/attachments/2898474/5083078/PBH%20relics%20as%20DM%20-%20NExT.pdf)
- [Rovelli & Vidotto 2018 (arXiv 1805.03872)](https://arxiv.org/abs/1805.03872)
