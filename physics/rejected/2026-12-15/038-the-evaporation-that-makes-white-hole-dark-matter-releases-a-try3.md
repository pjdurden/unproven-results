# The evaporation that makes white-hole dark matter releases at least 999 times its mass, and the release by any time s is capped by the cube root of s

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [038-the-evaporation-that-makes-white-hole-dark-matter-releases-a-try3.lean](038-the-evaporation-that-makes-white-hole-dark-matter-releases-a-try3.lean)

## Result

Let L(s) be the mass lost to Hawking evaporation by all primordial holes that have finished evaporating by time s and by today. It is measured per unit volume of the present universe, as initial mass minus end-state mass, and it is not reduced for later redshift. The definition of L does not mention white holes or dark matter. Let ρ_DM be the observed dark-matter density. Then:

1. **Floor.** L(today) ≥ 999 ρ_DM.
2. **Cap at every time.** For every s ≥ 0, L(s) ≤ ρ_DM · (s / (5120 π t_P))^(1/3).

So the dark matter we weigh today bounds a different quantity, the energy released by dying black holes, from both sides. The release was at least 999 times the present dark-matter density. It also could not have come arbitrarily early, because the cap limits its whole history.

Approximate values of the cap, using t_P ≈ 5.4 × 10^-44 s:

| Time s | Cap on L(s) / ρ_DM |
|---|---|
| 1 second | about 10^13 |
| recombination | about 2 × 10^17 |
| today | about 8 × 10^18 |

A larger release by holes finished by one of these times would contradict the hypothesis, whatever the mass spectrum of the holes. L(s) counts only holes that have finished. It leaves out what unfinished holes have radiated so far.

## How it follows from the hypothesis

1. **Every finished hole is in today's dark-matter budget.** By the hypothesis, each evaporated hole became a white hole that still exists. The sum defining L therefore runs only over species that also appear in the remnant density ρ_rem.
2. **Floor for each species** (`floor_aux`). A remnant weighs at most 10 m_P and its parent at least 10^6 m_P, so the mass lost is at least 99999 times the remnant mass. Summing gives L(today) ≥ 99999 ρ_rem.
3. **Floor in terms of dark matter** (`main`, first part). Remnants are at least 1% of the dark matter, so L(today) ≥ 999 ρ_DM.
4. **Time bounds size** (`cube_le`, `size_of_time`). Put c = (s / (5120 π t_P))^(1/3). If a hole finished by time s, the Hawking law gives (m0/m_P)^3 ≤ c^3, hence m0 ≤ c m_P.
5. **The remnant's minimum mass turns size into dark matter** (`cap_aux`). Each remnant weighs at least m_P, so m0 ≤ c m_P ≤ c · (remnant mass). Each hole finished by s thus lost at most c times the mass it left behind. Finished species that miss the deadline s add nothing to the left side and a nonnegative amount to the right. Summing gives L(s) ≤ c ρ_rem.
6. **Budget** (`main`, second part). Since ρ_DM = ρ_rem + ρ_other with ρ_other ≥ 0, we have ρ_rem ≤ ρ_DM, so L(s) ≤ c ρ_DM.

The two bounds use opposite sides of the claim. The floor needs remnants to be light and to be a real share of the dark matter. The cap needs every hole to leave something at least as heavy as the Planck mass, and that residue to fit inside the observed dark matter.

## Why the hypothesis is needed

Hawking evaporation alone relates neither bound to dark matter. Each part fails in some world allowed by the background model:

- **Cap** (`needs`). In `wFlash`, holes of 10^6 Planck masses evaporate completely and leave no remnant. With number density 2 and ρ_DM = 1 in Planck units, the release is 2 × 10^6, while the cap at the moment they finish is 10^6. Nothing is left to count against the dark matter, so nothing limits the number of holes.
- **Floor** (`floor_needs`). In `wEmpty` there are no primordial holes and the dark matter is something else. The release is 0, below 999 ρ_DM.

```lean
open Classical in
/-- Mass lost to Hawking evaporation, per unit volume of the present universe,
by all holes that have finished evaporating by time `s` (and by today):
initial mass minus end-state mass, weighted by number density. The definition
does not refer to what the holes became, nor to dark matter. -/
def World.lostBy (w : World) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.evapTime i ≤ s
    then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The total mass lost by evaporated holes is at least 999 times the
dark-matter density, and the mass lost by holes finished by time `s` is at most
the dark-matter density times the cube root of `s / (5120 π t_P)`. -/
def Result (w : World) : Prop :=
  999 * w.rhoDM ≤ w.lostBy w.tUniv ∧
  ∀ s : ℝ, 0 ≤ s →
    w.lostBy s ≤
      w.rhoDM * (s / (5120 * Real.pi * w.tP)) ^ ((1 : ℝ) / 3)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH**
- The body of the write-up is accurate. It defines L(s) as mass lost only by holes that have finished evaporating by s and by today, with no redshift. The floor and cap agree with the Lean, and I rechecked the table values: about 10^13, 2×10^17 and 8×10^18.
- The headline goes further than Result. It says "the release by any time s is capped". Result caps only holes that have already finished.
- Radiation from unfinished holes is uncapped. In the Lean model their number density is not tied to ρ_DM or ρ_other, so the headline read literally does not follow.
- The line that the cap "limits its whole history" has the same problem. The disclaimer comes only after the table.
- This is fixable by writing "mass lost by holes finished by time s" in the headline. As submitted, the claim says more than Result.

**FROM_WILD**
- The hypothesis is formally needed: the counterexamples `wFlash` and `wEmpty` show that. But the white-hole content does no work.
- These parts are never used quantitatively: tunnelling, the huge interior volume, the m0^4 lifetime scaling and the zero cross-section. The `whiteHole` label only admits a species to the sum ρ_rem.
- What is used is that each evaporated hole leaves a surviving relic of mass between m_P and 10 m_P, and that the relics fit in the dark-matter budget. Any stable Planck relic gives the same result.
- The floor is arithmetic on chosen cutoffs. The modelling assumption m0 ≥ 10^6 m_P and the encoded 10 m_P maximum give a ratio of 99999. The encoded 1% share turns that into 999. The number is not a prediction of Rovelli and Vidotto.
- The cap is one line: n·m0 = (m0/m_P)·(n·m_P) ≤ (m0/m_P)·ρ_DM, with m0/m_P rewritten through the assumed Hawking law. It restates "relics must not exceed the dark matter", multiplied by the parent-to-relic mass ratio.

**NOVELTY**
- The cap is the standard Planck-relic bound in different variables. Requiring relics of mass κ m_P not to exceed the dark matter gives β′(M) < (about 10^-28 to 10^-27) κ^-1 (M/m_P)^(3/2). Since β′ scales as M^(1/2) times the comoving mass density of the holes, this is the same as n·M ≤ (M/κ m_P) ρ_DM.
- Replacing M with evaporation time, M ∝ t^(1/3), is a textbook change of variable.
- I did not find the exact packaging: a cumulative L(s) for a mixed spectrum, or the 999 floor. I count those as repackaging, not new physics.
- The bound formula comes from search-result summaries of the reviews. My direct fetches of the Carr et al. full texts were cut off before their relic sections, so I did not read the equation in place. The equivalence to the cap is my own derivation.

**Searches**
- White-hole remnants with Hawking energy release and the m0/m_P ratio.
- Planck-relic limits on β (MacGibbon, Barrow, Carr).
- Upper bounds on energy injected by evaporation, from relic density.
- Relic density and the (M/M_P)^(3/2) bound.

**URLs**
- https://www.nature.com/articles/329308a0 : "Can Planck-mass relics of evaporating black holes close the Universe?", the 1987 origin of the argument.
- https://arxiv.org/pdf/0912.5297 : Carr et al., constraints on primordial black holes; surfaced by the relic-bound search.
- https://arxiv.org/pdf/0903.3184 : generalised primordial black hole constraints; surfaced by the same search.
- https://arxiv.org/pdf/2002.12778 : later review. It confirms relic-based constraints below 10^6 g.
- https://arxiv.org/pdf/1607.06077 : primordial black holes as dark matter; surfaced by the same search.
- https://ar5iv.labs.arxiv.org/html/2101.01949 : "Closer look at white hole remnants". It already applies the relic-density constraint to white-hole remnants, with a factor 1/M_i from the relic-to-parent mass ratio, and finds a negligible density after inflation.
- https://ar5iv.labs.arxiv.org/html/1804.04147 : Rovelli and Vidotto. It gives the m0^3 and m0^4 lifetimes and the window 10^10 g ≤ m0 < 10^15 g. The fetched summary found no radiated-energy budget.
- https://arxiv.org/abs/1805.03872 : the source paper. I could read only the abstract, which has no such bound.

**Verdict:** not worth keeping. It is generic Planck-relic bookkeeping with a white-hole label.
