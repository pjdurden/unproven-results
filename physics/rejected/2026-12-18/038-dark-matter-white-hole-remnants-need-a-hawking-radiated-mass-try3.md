# Dark-matter white-hole remnants need a Hawking-radiated mass budget of at least 999 times the dark-matter density, and a universe older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [038-dark-matter-white-hole-remnants-need-a-hawking-radiated-mass-try3.lean](038-dark-matter-white-hole-remnants-need-a-hawking-radiated-mass-try3.lean)

## Result
Suppose the dark matter is (at least 1%) Rovelli–Vidotto white-hole remnants. Then two things follow.

1. **Radiated mass budget.** Take every primordial species that has finished evaporating. Count it by today's number density (which is comoving, since holes and remnants correspond one to one). The total mass these holes radiated away, Σ n_i (m0_i − m_rem,i), is at least 999 times the present dark-matter density. Each gram of remnant dark matter is left over from about a hundred thousand grams of progenitor mass that went into Hawking radiation.
2. **Minimum age.** The universe must be older than 5120π·10^18 t_P, about 1.6·10^22 Planck times. Otherwise no macroscopic hole could have evaporated yet, and there would be no remnants at all.

## How it follows from the hypothesis
1. **Every hole evaporates slowly.** Because every hole starts at m0 ≥ 10^6 m_P, its evaporation time is at least 5120π t_P (10^6)^3 = 5120π·10^18 t_P (lemma `evap_lb`).
2. **Each remnant comes from a far heavier hole.** For each species i < n there are two cases.
   - If the species has evaporated, the hypothesis caps its remnant mass at 10 m_P. Since m0 ≥ 10^6 m_P, this gives m0 − 100000·m_rem ≥ 0. So m0 − m_rem ≥ 99999·m_rem, and in particular m0 − m_rem ≥ 0.
   - If it has not evaporated, it adds nothing to ρ_rem.
   
   Summing term by term (`Finset.sum_le_sum`) gives 99999·ρ_rem ≤ (total radiated mass).
3. **Remnants are at least 1% of dark matter.** The hypothesis gives ρ_rem ≥ ρ_DM/100. So the radiated mass is at least 999.99·ρ_DM, which is at least 999·ρ_DM because ρ_DM > 0.
4. **The universe is old enough.** Suppose t_Univ ≤ 5120π·10^18 t_P. By step 1 no species has evaporated, so every term of ρ_rem vanishes and ρ_rem = 0. That contradicts ρ_rem ≥ ρ_DM/100 > 0.

## Why the hypothesis is needed
Take a world with no primordial species at all (n = 0) and ρ_DM = 1. Then nothing has radiated, the radiated budget is 0, and it is less than 999·ρ_DM, so the Result fails.

The hypothesis is what rules this out. It says remnants carry a fixed fraction of the observed dark matter, and its Planck-scale mass cap means each remnant is only a tiny leftover of a macroscopic hole. Together these force a huge population of progenitors that have already evaporated.

```lean
open Classical in
/-- Total mass radiated away (in present comoving number density) by all species
that have finished Hawking evaporation: sum of n_i (m0_i - m_rem,i). -/
def radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The evaporated population radiated at least 999 times the present dark-matter
density, and the universe is older than 5120 π 10^18 Planck times. -/
def Result (w : World) : Prop :=
  999 * w.rhoDM ≤ radiated w ∧
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two headline statements match `Result`: radiated ≥ 999·ρ_DM, and t_Univ > 5120π·10^18 t_P. But the English also says each gram of remnant comes from about 10^5 grams of progenitor mass. `Result` contains no per-gram ratio. That figure comes from the proof's intermediate bound of 99999·ρ_rem, which is then weakened to 999·ρ_DM. "About" is also wrong, since it is a lower bound. The English therefore claims more than `Result`, so MATCH is NO.
- **"Radiated budget" has no clear physical meaning.** It multiplies today's number density by the initial mass m0. Hawking radiation redshifts and is not part of today's matter budget. So 999·ρ_DM is a bookkeeping number, not a mass density that exists today.
- **FROM_WILD.** The proof uses only two parts of the hypothesis: remnant mass ≤ 10 m_P and ρ_rem ≥ ρ_DM/100. Combined with the modelling axiom m0 ≥ 10^6 m_P, the 999 factor is just arithmetic: 10^6/10 = 10^5, times 1/100, rounded down. The age bound comes straight from the hard-coded evaporation law and the 10^6 floor. "Something has evaporated" also follows from ρ_rem > 0.
- **Nothing specific to Rovelli–Vidotto is used.** The tunnelling into a white hole, the m^4 lifetime, the interior volume and darkness never enter the proof. Any model in which evaporated holes leave Planck-mass relics gives the same result. The numbers (1%, 10 m_P, 10^6 m_P) are arbitrary encoding choices, not physics.
- **NOVELTY.** That Planck-mass relics from evaporated primordial black holes require a progenitor population far heavier than today's dark-matter density, and that evaporation must already have happened, is standard. It goes back to MacGibbon (1987), Barrow–Copeland–Liddle (1992) and Carr–Gilbert–Lidsey (1994), and appears in Carr et al.'s PBH constraint reviews. Recent work turns it into quantitative bounds on the initial primordial black-hole fraction.
- **Verdict:** not worth keeping. It is a renamed and weakened version of known relic mass-budget arithmetic.
- **Search:** "Planck mass relics primordial black hole evaporation dark matter initial mass fraction constraint".

Sources:
- [Rovelli–Vidotto 1805.03872](https://arxiv.org/abs/1805.03872)
- [Constraints on Primordial Black Holes (Carr et al., 2002.12778)](https://arxiv.org/pdf/2002.12778)
- [New cosmological constraints on PBHs (0912.5297)](https://arxiv.org/pdf/0912.5297)
- [Planck Constraint on Relic PBHs (1612.07738)](https://arxiv.org/pdf/1612.07738)
- [Ultra-light PBHs through relic formation (2506.16154)](https://arxiv.org/pdf/2506.16154)
- [GW constraint on Planck-mass relics (2509.20533)](https://web3.arxiv.org/pdf/2509.20533)
- [PBHs as Dark Matter (1607.06077)](https://arxiv.org/pdf/1607.06077)
