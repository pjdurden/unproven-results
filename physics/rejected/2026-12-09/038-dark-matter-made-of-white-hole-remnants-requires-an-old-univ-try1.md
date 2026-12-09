# Dark matter made of white-hole remnants requires an old universe and a huge number of remnants

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [038-dark-matter-made-of-white-hole-remnants-requires-an-old-univ-try1.lean](038-dark-matter-made-of-white-hole-remnants-requires-an-old-univ-try1.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two things follow:

1. **Age bound.** The universe is older than 5120 π · 10^18 Planck times. That is the evaporation time of the lightest allowed primordial hole.
2. **Number bound.** Count only the species that have already finished evaporating. Their combined present number density is at least ρ_DM / (1000 m_P).

So dark matter would have to be a very dilute gas of point-like dark objects, and the number of objects is fixed by the dark-matter density in Planck units. A model in which the universe is younger than about 10^22 Planck times cannot have this kind of dark matter at all.

## How it follows from the hypothesis
1. The hypothesis says ρ_rem ≥ ρ_DM/100, and ρ_DM > 0, so ρ_rem > 0.
2. Each term of ρ_rem is zero unless its species i < n has evaporated. If no such species existed, ρ_rem would be 0, which contradicts step 1. So some species i < n has evaporated, which means 5120 π t_P (m0_i/m_P)^3 < t_Univ.
3. Every primordial hole is macroscopic: m0_i ≥ 10^6 m_P. So (m0_i/m_P)^3 ≥ 10^18, and t_Univ > 5120 π · 10^18 t_P.
4. Compare ρ_rem with the sum over evaporated species, term by term:
   - If a term of ρ_rem is nonzero, the species has evaporated. The hypothesis then caps its remnant mass at 10 m_P, so numDens_i · remMass_i ≤ 10 m_P · numDens_i.
   - Every other term is 0, and 0 is at most the matching nonnegative comparison term.
   
   Adding up gives ρ_rem ≤ 10 m_P · N_evap.
5. Combining step 4 with ρ_DM/100 ≤ ρ_rem gives ρ_DM ≤ 1000 m_P · N_evap.

## Why the hypothesis is needed
Nothing in a bare `World` links the age of the universe or the dark-matter density to the hole population. Take a world with t_Univ = 1 t_P and no holes at all. It satisfies every structural axiom, but the age bound fails. Both bounds come only from the claims that remnants exist today, carry a real share of the dark matter, have Planck-scale mass, and can only come from holes that have finished evaporating.

```lean
open Classical in
/-- Present total number density of species that have finished evaporating. -/
def evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * evapNumDens w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered bounds do match Result: t_Univ > 5120π·10^18 t_P, and ρ_DM ≤ 1000 m_P·N_evap. The English goes further in three ways. (a) "A very dilute gas of point-like dark objects" is not in Result. Result says nothing about size or spatial distribution, and the hypothesis itself gives the remnants huge interior volume. (b) "Suppose remnants make up ≥1%" makes it sound like the 1% clause is the only premise. The proof also needs the ≤10 m_P mass cap and the macroscopic assumption. (c) "The lightest allowed primordial hole" is just the 10^6 m_P modelling cutoff, which was picked by hand. It is not a physical bound. These extras make the claim bigger than the theorem, so the answer is NO.
- **FROM_WILD.** The age bound uses nothing from the white-hole hypothesis. ρ_rem > 0 forces some species to have evaporated, because of how ρ_rem is defined. Then the hand-picked assumption m0 ≥ 10^6 m_P plus the Hawking-time formula gives t_Univ > 5120π·10^18 t_P. Any premise of the form "evaporated holes leave anything that contributes ≥1% of the DM" gives the same bound. So it comes from bookkeeping plus a modelling assumption. The number bound is just n ≥ ρ/m_max, applied with m_max = 10 m_P and the 1% factor. It is division, and works for any heavy relic of bounded mass. The genuinely wild content plays no role: tunnelling to a white hole, the m^4 lifetime, the huge interior volume, and the zero cross-section. Every scenario with Planck-mass relics as dark matter (MacGibbon 1987, Barrow–Copeland–Liddle, Chen–Adler, and others) gives the same two statements. The hypothesis is used only decoratively.
- **NOVELTY.** Both statements are textbook consequences of Planck-relic dark matter. Rovelli–Vidotto give the number density themselves: local DM ≈ 0.01 M_⊙/pc³ means about one Planck-mass white hole per 10^4 km³. They also discuss the need for primordial holes that have already evaporated, produced around reheating. "The universe must be older than the evaporation time of the formed holes" is true by construction. I ran one search on the Rovelli–Vidotto remnant papers. It found the number-density estimate in 1804.04147 and the reheating-production argument in 1805.03872. It did not turn up a separate derivation of the age bound, but that bound only restates the evaporation condition with this model's 10^6 m_P cutoff plugged in.
- **Verdict:** not worth keeping. It is a restatement of "Planck-mass relics as DM need n ≈ ρ_DM/m_P and need the holes to have evaporated." The "age bound" depends entirely on the arbitrary 10^6 m_P cutoff.

Sources:
- [arXiv:1805.03872 (Small black/white hole stability and dark matter)](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 (White-hole dark matter and the origin of past low-entropy)](https://arxiv.org/pdf/1804.04147)
- [ar5iv 1804.04147](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [Rovelli CERN talk slides](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
