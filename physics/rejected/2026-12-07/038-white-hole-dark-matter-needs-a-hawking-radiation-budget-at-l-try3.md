# White-hole dark matter needs a Hawking-radiation budget at least 999 times the dark-matter density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-a-hawking-radiation-budget-at-l-try3.lean](038-white-hole-dark-matter-needs-a-hawking-radiation-budget-at-l-try3.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two things follow.

1. **Radiated energy.** The holes that have already evaporated must have given off, as Hawking radiation, a lot of mass-energy. Counted with today's number densities, and before any redshift, it is at least 999 times the observed dark-matter density ρ_DM:
   Σ over evaporated species of n_i (m0_i − m_rem,i) ≥ 999 ρ_DM.
   So the dark matter is the leftover ash, about one part in 10^5 of the original mass of the holes.
2. **Age of the universe.** At least one species has already finished evaporating. So the universe must be older than 5120 π · 10^18 Planck times.

## How it follows from the hypothesis
1. **Lower bound on evaporation time.** Every primordial hole has m0 ≥ 10^6 m_P. So (m0/m_P)^3 ≥ 10^18, and every species has t_evap ≥ 5120 π 10^18 t_P (`evap_lower`).
2. **Each evaporated hole radiates far more than it leaves.** The hypothesis says every evaporated species ends as a white hole with mass at most 10 m_P. Since m0 ≥ 10^6 m_P ≥ 10^5 m_rem, the mass radiated per hole satisfies m0 − m_rem ≥ 99999 m_rem. Multiplying by n_i ≥ 0 gives the bound for each species.
3. **Species that are not counted.** A species that has not evaporated adds nothing to either sum. An evaporated species that somehow fails the remnant conditions still adds a non-negative radiated amount, because m_rem ≤ 10 m_P ≤ m0. So 99999 ρ_rem ≤ radiated density, by a termwise sum comparison.
4. **Use the dark-matter share.** The hypothesis gives ρ_rem ≥ ρ_DM/100. Then radiated ≥ 999.99 ρ_DM ≥ 999 ρ_DM.
5. **Some species has already evaporated.** ρ_rem ≥ ρ_DM/100 > 0, so the finite sum defining ρ_rem has a nonzero term. That term's condition must hold, so that species has evaporated: t_evap < t_Univ. Combined with step 1, t_Univ > 5120 π 10^18 t_P.

## Why the hypothesis is needed
Without the claim that evaporated holes become dark remnants making up part of the dark matter, nothing forces any evaporation to have happened. Take a world with no primordial species at all (`n = 0`) and ρ_DM = 1. Its radiated density is 0, which is less than 999, so the Result fails.

The two conclusions do not come from any single clause of the hypothesis. They come from putting several clauses together:
- the dark-matter fraction (ρ_rem ≥ ρ_DM/100),
- the Planck-scale remnant mass,
- the claim that every evaporated hole becomes such a remnant,
- the macroscopic formation mass,
- and an existence argument over the finite population of species.

```lean
open Classical in
/-- Total mass-energy radiated by the species that have finished evaporating,
counted per present unit volume (present number density times mass lost),
before any redshift. -/
def World.radiatedDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The evaporated primordial holes radiated at least 999 times the observed
dark-matter density, and the universe is older than 5120 π 10^18 Planck times. -/
def Result (w : World) : Prop :=
  999 * w.rhoDM ≤ w.radiatedDens ∧ 5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The two numbered conclusions match the Result: 999·ρ_DM ≤ radiatedDens, and t_Univ > 5120π·10^18 t_P. But the English adds a claim the Result does not contain: "the dark matter is the leftover ash, about one part in 10^5 of the original mass of the holes." That remnant-to-initial mass ratio is a property of the hypothesis. The Result does not state it. It only gives a lower bound of 999 on the radiated-to-DM ratio, which is a different quantity. The headline also calls this a "Hawking-radiation budget." In fact it is undiluted mass loss × today's number density, "before any redshift." That is not a physical energy budget, and the label invites misreading. Since I'm unsure, the answer is NO.

**FROM_WILD.** The proof uses only two things from the hypothesis: (a) remnant mass ≤ 10 m_P, and (b) ρ_rem ≥ ρ_DM/100. The Result then follows from the modelling assumption m0 ≥ 10^6 m_P by arithmetic: 10^6/10 = 10^5, and 10^5/100 = 10^3. The age bound is even weaker. It is just t_evap of the smallest allowed hole, about 10^22 t_P, which is about 10^-21 s. All of the actually wild content goes unused:
- the white-hole tunnelling,
- the (m0/m_P)^4 lifetime,
- the huge interior volume,
- the zero cross-section.

Any "Planck-mass relics are ≥1% of the DM" model gives the same bound, for example MacGibbon 1987 or Barrow–Copeland–Liddle 1992. The hypothesis is used in a decorative, instantiated way.

The "before any redshift" quantity is also physically empty. The radiation emitted in the early universe redshifts away, so a ratio of 999 with no dilution constrains nothing observable. The 1% threshold and the 10^6 m_P floor are artefacts of the model's numbers.

**NOVELTY.** The observation that PBH relics must start with roughly m0/m_P times their relic abundance, radiating almost all of their mass, is standard bookkeeping in the Planck-relic and PBH literature. The same goes for the Planck-star / Rovelli–Vidotto remnant abundance estimates. Search: "Planck mass relics evaporated primordial black holes dark matter initial abundance ratio". It returned relic-abundance analyses that treat exactly this mass-loss relation.

Verdict: not worth keeping. It is trivial arithmetic on a generic Planck-relic assumption, with the wild part decorative and a physically meaningless "pre-redshift" headline.

Sources:
- [Comprehensively Constraining Ultra-Light PBHs Through Relic Formation (arXiv:2506.16154)](https://arxiv.org/pdf/2506.16154)
- [Could Planck Star Remnants be Dark Matter? (arXiv:2506.03334)](https://arxiv.org/pdf/2506.03334)
- [Primordial black holes: constraints, potential evidence and prospects (arXiv:2601.06024)](https://arxiv.org/pdf/2601.06024)
- [Primordial black holes from the preheating instability (arXiv:1907.04236)](https://arxiv.org/pdf/1907.04236)
- [Rovelli & Vidotto 2018 (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872)
