# White-hole dark matter hides at least 10^21 Planck volumes of interior per Planck mass

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean](038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean)

## Result
Define the **hidden interior volume density** as the total interior volume per unit of ordinary space. It sums over every end-state object that meets three conditions: its parent hole has finished evaporating, it has zero non-gravitational cross-section, and it still exists today.

V_hid = Σ_i n_i · V_i, summed over the species that evaporated, are dark (σ_i = 0) and survive today.

The result is

10^21 · l_P^3 · ρ_DM ≤ m_P · V_hid.

So on average, each Planck mass of observed dark matter holds at least 10^21 Planck volumes of hidden interior space. Seen from outside, a Planck-mass object takes up about one Planck volume. The dark sector as a whole is therefore at least 21 orders of magnitude bigger on the inside than its mass suggests from outside. The bound uses only the observed dark-matter density. It does not depend on the formation masses, the number densities or the age of the universe.

## How it follows from the hypothesis
1. Take a species i < n whose term counts in ρ_rem: it evaporated, became a white hole, and survives today. The hypothesis gives three facts about it:
   - It is dark (σ_i = 0), so it also counts in V_hid.
   - Its mass satisfies M_i ≤ 10 m_P.
   - Its interior volume satisfies V_i ≥ (m0_i/m_P)^4 l_P^3.
2. The hole was macroscopic, so m0_i/m_P ≥ 10^6. Raising this to the fourth power gives V_i ≥ 10^24 l_P^3.
3. Put the mass cap and the volume bound together, using n_i ≥ 0:
   10^23 l_P^3 · n_i M_i ≤ 10^23 l_P^3 · n_i · 10 m_P = m_P · n_i · 10^24 l_P^3 ≤ m_P · n_i V_i.
4. Now take a species that does not count in ρ_rem. Its ρ_rem term is 0. Its V_hid term is either 0 or n_i V_i. In the second case the species evaporated, so the hypothesis gives V_i ≥ (m0_i/m_P)^4 l_P^3 ≥ 0, and the term is non-negative. So the inequality from step 3 holds for every term.
5. Summing over all species gives 10^23 l_P^3 ρ_rem ≤ m_P V_hid.
6. The remnants are at least 1% of the dark matter: ρ_DM/100 ≤ ρ_rem. So 10^21 l_P^3 ρ_DM = 10^23 l_P^3 (ρ_DM/100) ≤ 10^23 l_P^3 ρ_rem ≤ m_P V_hid.

## Why the hypothesis is needed
The model's bookkeeping says nothing about the interior volume or cross-section of an end-state object. In the world `wNo`, evaporated holes leave nothing and have zero interior volume. There V_hid = 0 while ρ_DM = 1 > 0, so the Result fails.

The bound needs four parts of the hypothesis working together:
- The m^4 "huge interior" scaling supplies the volume.
- The Planck-scale mass cap turns mass density into a count of objects.
- The zero cross-section and survival clauses place those objects in the dark, present-day sector.
- The 1% clause ties all of this to the observed ρ_DM.

A generic Planck-relic dark-matter model, with relics of ordinary interior size, gives V_hid of order l_P^3 per relic. That misses the bound by about 21 orders of magnitude.

```lean
open Classical in
/-- Present spatial density of interior volume hidden inside end-state objects
of evaporated holes that are non-interacting (zero non-gravitational
cross-section) and still exist today. -/
def hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.remCross i = 0 ∧ w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- Every Planck mass of dark matter hides at least 10^21 Planck volumes of
interior space. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * hiddenVol w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and formula say the same thing as `Result`: 10^21·l_P³·ρ_DM ≤ m_P·V_hid, where V_hid sums over evaporated, zero-cross-section objects that still exist today. The phrase "21 orders of magnitude bigger on the inside" is commentary on that same inequality and adds no new claim. "Independent of formation masses or age" is fair, because the hypothesis bounds remove those quantities.
- **FROM_WILD: NO.** The result is just arithmetic on numbers the formalization put in by hand: 10^24 / 10 / 100 = 10^21.
  - 10^24 comes from the `macroscopic` assumption (m0 ≥ 10^6 m_P) raised to the fourth power through the stipulated clause V ≥ (m0/m_P)^4 l_P³.
  - /10 is the stipulated mass cap of 10 m_P.
  - /100 is the stipulated 1% clause.
  - The "wild" physics never does any work here. The white-hole tunnelling mechanism, the information storage and the dark-matter identification are never used beyond these inequalities. The constant 10^21 is an artefact of the chosen cutoffs (10^6, 10, 1%).
  - In short, the "huge interior" clause has been rewritten as a volume-per-mass ratio. That makes it a restatement or instantiation of the hypothesis, not a consequence of it. `wNo` only shows that the hypothesis is not vacuous. It does not show that the derivation means anything.
  - The m^4 volume scaling is also shaky. In the literature, m^4 usually refers to the white-hole lifetime. The Christodoulou–Rovelli interior volume grows linearly with advanced time, roughly ~m²·v, which gives about m^5 at the Page/evaporation time. So the formal clause may not even be faithful to the source.
- **NOVELTY: KNOWN.** Rovelli and Vidotto explicitly describe the remnants as "Planck-size white holes with a large interior", and they discuss the interior volume as a store of information. The quantitative "volume per Planck mass" form is a trivial repackaging of that.
- **Verdict:** Not worth keeping. It is decorative arithmetic on stipulated bounds.

Searches: "Rovelli Vidotto white hole remnant interior volume m^4 dark matter Planck mass large interior"

Sources:
- [arXiv:1805.03872 (Rovelli–Vidotto, Small black/white hole stability and dark matter)](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 (White-hole dark matter and the origin of past low-entropy)](https://arxiv.org/abs/1804.04147v3)
- [ar5iv 1804.04147](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [arXiv:1802.04264](https://arxiv.org/pdf/1802.04264v1)
