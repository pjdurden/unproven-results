# Planck-mass remnant dark matter needs a large number density of evaporated holes

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [038-planck-mass-remnant-dark-matter-needs-a-large-number-density-try1.lean](038-planck-mass-remnant-dark-matter-needs-a-large-number-density-try1.lean)

## Result
Count the present number density of primordial black-hole species that have finished evaporating. If white-hole remnants are dark matter, this density is at least

  N_evap ≥ ρ_DM / (1000 m_P).

So a fixed amount of dark matter needs a minimum number of fully evaporated holes per unit volume, set only by the Planck mass. For the mean cosmic dark-matter density (about 2×10⁻²⁷ kg/m³), this is roughly 10⁻²² holes per cubic metre. Dark matter made of stellar-mass holes would be about 10³⁸ times sparser. Evaporation has to have completed for a huge population of primordial holes, not a rare few.

## How it follows from the hypothesis
1. Take the term-by-term sums. The remnant density ρ_rem is a sum over species of numDens·remMass, counted only when the species evaporated, became a white hole, and survives today. N_evap is the sum of numDens over evaporated species. We show each term of ρ_rem is at most 10 m_P times the matching term of N_evap. Factoring the constant 10 m_P into the sum (`Finset.mul_sum`) lets us compare the sums with `Finset.sum_le_sum`.
2. If species i evaporated, the first clause of the hypothesis gives remMass i ≤ 10 m_P. Since numDens i ≥ 0, the remnant term is at most numDens·10 m_P. If the remnant condition fails, the term is 0 ≤ 10 m_P·numDens.
3. If species i did not evaporate, both terms are 0.
4. Together this gives ρ_rem ≤ 10 m_P·N_evap.
5. The dark-matter clause gives ρ_DM/100 ≤ ρ_rem. Chaining the two inequalities: ρ_DM ≤ 1000 m_P·N_evap. Since m_P > 0, we divide.

## Why the hypothesis is needed
Without the hypothesis, the dark matter can be anything, and the population of evaporated holes can be empty. Take the `wYes` population with present number density 0. Then N_evap = 0, but ρ_DM/(1000 m_P) = 1/1000, so the Result fails. The bound needs both parts of the hypothesis: remnants carry at least 1% of the dark matter, and each remnant has at most Planck-scale mass (≤ 10 m_P).

```lean
open Classical in
/-- Present number density of holes in species that have finished evaporating. -/
def World.evapCount (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The number density of evaporated primordial holes is at least ρ_DM / (1000 m_P). -/
def Result (w : World) : Prop :=
  w.rhoDM / (1000 * w.mP) ≤ w.evapCount
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formula is right: `Result` says ρ_DM/(1000·m_P) ≤ N_evap, and the English says the same. The problem is the surrounding text. It adds claims that `Result` does not contain:
  - the numbers "~10⁻²² holes per m³" and "10³⁸ times sparser than stellar-mass holes";
  - the conclusion "evaporation has to have completed for a huge population of primordial holes."

  The numbers are correct (2×10⁻²⁷ kg/m³ ÷ 2.2×10⁻⁵ kg ≈ 10⁻²² m⁻³; M☉/m_P ≈ 10³⁸), but they are extra. "Huge population" is an interpretation of a tiny density (about one hole per 10¹³ km³). The text also says "number density of primordial black-hole species" when it means holes. It claims more than `Result` says, so the answer is NO.
- **FROM_WILD.** The proof only uses that n ≥ ρ/m_max for objects of mass at most m_max. The factor 1000 is just the two thresholds the formalization chose: remMass ≤ 10 m_P and ρ_rem ≥ ρ_DM/100. The proof never touches the wild parts of the hypothesis: tunnelling to a *white hole*, the lifetime ∝ m⁴, the huge interior volume, zero cross-section, or survival to today (survival only makes ρ_rem smaller, which helps). The same bound holds for *any* Planck-mass relic that makes up ≥1% of dark matter, such as the MacGibbon (1987) Hawking-evaporation relics or generic Planck relics. The bound is a restatement of "dark matter is ≥1% Planck-mass objects" plus mass = number × mass-per-object.
- **NOVELTY.** Rovelli–Vidotto make this estimate themselves. Their essay "White-hole dark matter and the origin of past low-entropy" (arXiv:1805.03872) turns the local dark-matter density ~0.01 M☉/pc³ into about one Planck-mass white hole per 10⁴ km³, which is n ≈ ρ_DM/m_P. I checked it: 6.8×10⁻²² kg/m³ × 10¹³ m³ ≈ 7×10⁻⁹ kg ≈ 0.3 m_P, so the figure holds. The search tool's own commentary called the figure wrong, but it used 10⁴ km³ = 10²¹ m³ instead of 10¹³ m³, so its objection is a unit slip. A 2025 paper on Planck-star relics does the same density-to-count step ("~200 relics within the Earth's volume"). The Lean `Result` is a weaker form of these estimates, loosened by a factor of 1000.
- **Verdict:** not worth keeping. The result is trivial and generic to any relic, and it is already in the source paper.

Sources:
- [Rovelli & Vidotto, White-hole dark matter and the origin of past low-entropy (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872v2)
- [Rovelli & Vidotto, Small black/white hole stability and dark matter (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v3)
- [Barrau et al., Closer look at white hole remnants (arXiv:2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [Could Planck Star Remnants be Dark Matter? (arXiv:2506.03334)](https://arxiv.org/pdf/2506.03334)
- [Rovelli 2024 review (arXiv:2407.09584)](https://arxiv.org/abs/2407.09584)
