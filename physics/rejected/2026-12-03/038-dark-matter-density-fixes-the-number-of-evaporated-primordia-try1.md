# Dark-matter density fixes the number of evaporated primordial black holes to within a factor of 1000

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [038-dark-matter-density-fixes-the-number-of-evaporated-primordia-try1.lean](038-dark-matter-density-fixes-the-number-of-evaporated-primordia-try1.lean)

## Result
Take any world where the hypothesis holds. Let N_evap be the present number density of primordial black holes that have already finished Hawking evaporation, summed over all species. Then

ρ_DM / (1000 m_P) ≤ N_evap ≤ ρ_DM / m_P.

In the Lean statement both bounds are multiplied through: ρ_DM ≤ 1000 m_P N_evap and m_P N_evap ≤ ρ_DM.

So the observed dark-matter density sets how many black holes have already evaporated, to within three orders of magnitude, with no input about their formation masses or how they formed. Take the cosmic mean ρ_DM ≈ 2×10⁻²⁷ kg/m³ and m_P ≈ 2×10⁻⁸ kg. Then N_evap lies roughly between 10⁻²² and 10⁻¹⁹ per cubic metre. That means about one evaporated hole in every cube a few thousand to a few tens of thousands of kilometres on a side. There must be at least one evaporated hole, and there cannot be more than this.

## How it follows from the hypothesis
1. **Remnant density is a sum over evaporated holes.** Pick a species i < n that has evaporated. The hypothesis says its fate is a white hole that survives until today. So the condition in `rhoRem` holds exactly when species i has evaporated, and ρ_rem = Σ over evaporated i of numDens_i · remMass_i (`rhoRem_eq`).
2. **Lower bound on ρ_rem.** Each remnant has remMass_i ≥ m_P and numDens_i ≥ 0. Comparing term by term gives m_P · N_evap ≤ ρ_rem (`mP_nEvap_le`).
3. **Upper bound on ρ_rem.** Each remnant has remMass_i ≤ 10 m_P. Comparing term by term gives ρ_rem ≤ 10 m_P · N_evap (`rhoRem_le`).
4. **Upper bound on N_evap.** ρ_DM = ρ_rem + ρ_other and ρ_other ≥ 0, so ρ_rem ≤ ρ_DM. With step 2 this gives m_P N_evap ≤ ρ_DM.
5. **Lower bound on N_evap.** Remnants are at least 1% of the dark matter, so ρ_DM ≤ 100 ρ_rem. With step 3 this gives ρ_DM ≤ 1000 m_P N_evap.

## Why the hypothesis is needed
Without the hypothesis, nothing links black-hole evaporation to dark matter. Take a world with no primordial black holes at all (n = 0) and positive dark-matter density. There N_evap = 0, so the lower bound ρ_DM ≤ 1000 m_P N_evap fails. The upper bound also fails without the hypothesis: in a world like `wNo`, evaporated holes leave nothing behind, so their number density can be arbitrarily large compared with ρ_DM / m_P. Both bounds come from three parts of the claim:
* every evaporated hole becomes a white hole that survives until today;
* each white hole has Planck-scale mass, between m_P and 10 m_P;
* these remnants are between 1% and 100% of the dark matter.

```lean
open Classical in
/-- Present number density of primordial black holes (all species) that have
already finished Hawking evaporation. -/
def World.nEvap (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The number density of evaporated primordial holes is pinned by the
dark-matter density: rhoDM / (1000 mP) ≤ nEvap ≤ rhoDM / mP. -/
def Result (w : World) : Prop :=
  w.rhoDM ≤ 1000 * w.mP * w.nEvap ∧ w.mP * w.nEvap ≤ w.rhoDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formulas are right: ρ_DM/(1000 m_P) ≤ N_evap ≤ ρ_DM/m_P. The numbers are also right: about 10⁻²² to 10⁻¹⁹ m⁻³, or one hole per cube roughly 2,000 to 20,000 km on a side. The English still claims more than Result says, in three places:
  - "There must be at least one evaporated hole" is wrong. Result gives a positive real number density. It does not give a whole number of holes.
  - "There cannot be more than this" is just the upper bound restated as if it were a separate fact.
  - The "why the hypothesis is needed" section says that in a world like `wNo` the evaporated density "can be arbitrarily large". This is not shown. In `wNo` as written, m_P·N_evap = 1 = ρ_DM, so the upper bound holds exactly. Only the n = 0 counterexample is actually shown to break the result.
  
  The headline "fixes the number of evaporated holes" also overstates what is a ×1000 window. Because of these overclaims, and since the brief says to answer NO when unsure, I answer NO.
- **FROM_WILD.** The result is bookkeeping, not physics. The only things it uses are:
  - ρ_rem = Σ n_i·m_i, which comes from the definition of `rhoRem`;
  - m_P ≤ m_i ≤ 10 m_P;
  - 0.01 ρ_DM ≤ ρ_rem ≤ ρ_DM.
  
  Dividing density by mass gives number density. The factor 1000 = 10 × 100 comes from two cutoffs the person who wrote the Lean model picked: "≤10 m_P" and "≥1%". It is not physics. The actual wild content goes unused: tunnelling into a white hole, the m⁴ lifetime, the huge interior volume and zero cross-section. Even survival is used only so that every evaporated species counts in `rhoRem`. So the result restates the hypothesis's mass and abundance clauses with the inequalities rearranged. It is not a consequence of the wild idea.
- **NOVELTY.** The estimate is already in the source literature. Rovelli and Vidotto (arXiv:1804.04147) turn the local dark-matter density (about 0.01 M☉/pc³) into about one Planck-mass white hole per 10,000 km³. That is the same number-density step, using local rather than cosmic-mean density. Barrau (arXiv:2101.01949) discusses limits on the remnant density. One search was enough to find this, and I didn't read the PDF to check the exact passage.
- **Verdict:** not worth keeping. The result is trivial arithmetic on bounds the formaliser chose, and the estimate is already known.

Sources:
- [Rovelli & Vidotto, arXiv:1804.04147](https://arxiv.org/abs/1804.04147v3)
- [Rovelli & Vidotto, arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2)
- [Barrau, Closer look at white hole remnants, arXiv:2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949)
