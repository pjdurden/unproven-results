# White-hole dark matter fixes the number density of dark objects, gives them a large hidden interior volume and makes them fully transparent

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-fixes-the-number-density-of-dark-obje-try3.lean](038-white-hole-dark-matter-fixes-the-number-density-of-dark-obje-try3.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter, as the hypothesis says. Count only the objects that still exist today: remnants of holes that have finished evaporating and whose white-hole phase is not over. Then:

1. **Number density.** Their total number density lies between ρ_DM/(1000 m_P) and ρ_DM/m_P. The density of dark compact objects is fixed to within a factor of 1000 by the observed dark-matter density alone. It does not depend on the unknown formation masses or abundances. For the local value ρ_DM ≈ 0.4 GeV/cm³ this is very roughly one object per 10⁴ to 10⁵ m³.
2. **Hidden interior volume.** Add up the interior volumes of these objects in a unit of ordinary space. The total is at least 10²¹ (ρ_DM/m_P) l_P³.
3. **Transparency.** Their total non-gravitational opacity, the sum of n·σ, is exactly zero.

## How it follows from the hypothesis
1. **Size of a remnant interior.** Write x = m0/m_P. The `macroscopic` assumption gives x ≥ 10⁶, so x⁴ ≥ 10²⁴ (lemma `x4_ge`).
2. **Upper bound on remnant mass density.** Each surviving remnant has mass at most 10 m_P. Summing term by term gives ρ_rem ≤ 10 m_P · N_rem.
3. **Lower bound on remnant mass density.** Each surviving remnant has mass at least m_P, so m_P · N_rem ≤ ρ_rem.
4. **Volume per remnant.** Each surviving remnant has interior volume at least x⁴ l_P³ ≥ 10²⁴ l_P³ (step 1). Summing gives V_hidden ≥ 10²⁴ l_P³ · N_rem.
5. **Cross-section.** Each surviving remnant has zero cross-section, so every term of the opacity sum vanishes.
6. **Lower bound on N_rem.** The dark-matter fraction gives ρ_DM/100 ≤ ρ_rem. With step 2 this gives ρ_DM ≤ 1000 m_P N_rem.
7. **Upper bound on N_rem.** The split ρ_DM = ρ_rem + ρ_other with ρ_other ≥ 0 gives ρ_rem ≤ ρ_DM. With step 3 this gives N_rem ≤ ρ_DM/m_P.
8. **Hidden-volume bound.** Steps 4 and 6 give V_hidden · m_P ≥ 10²⁴ l_P³ N_rem m_P ≥ 10²¹ l_P³ ρ_DM.

## Why the hypothesis is needed
Every part of the claim is used:
- the Planck-scale remnant mass (both sides of the mass window);
- the dark-matter fraction and the density split;
- the large interior volume;
- the zero cross-section.

Take the world `wNo`, where evaporated holes leave no remnant. There N_rem = 0, so the lower bound ρ_DM/(1000 m_P) ≤ N_rem fails, and with it the volume bound.

```lean
open Classical in
/-- Present number density of surviving white-hole remnants of evaporated holes. -/
def World.numRem (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i else 0

open Classical in
/-- Total interior volume of those remnants per unit ordinary volume. -/
def World.hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

open Classical in
/-- Total non-gravitational opacity (sum of n·σ) of those remnants. -/
def World.opacity (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remCross i else 0

/-- The number density of surviving remnants is pinned between ρ_DM/(1000 m_P)
and ρ_DM/m_P, their total interior volume per unit volume is at least
10^21 (ρ_DM/m_P) l_P^3, and their non-gravitational opacity is zero. -/
def Result (w : World) : Prop :=
  w.rhoDM / (1000 * w.mP) ≤ w.numRem ∧ w.numRem ≤ w.rhoDM / w.mP ∧
  10 ^ 21 * w.rhoDM * w.lP ^ 3 / w.mP ≤ w.hiddenVol ∧ w.opacity = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** Points 1 to 3 of the English claim match `Result`. The English also adds a numerical claim that `Result` does not contain, and that claim is wrong. The local density is ρ_DM ≈ 0.4 GeV/cm³ and m_P ≈ 1.22×10¹⁹ GeV. That gives ρ_DM/m_P ≈ 3×10⁻²⁰ cm⁻³ ≈ 3×10⁻¹⁴ m⁻³. So the claimed window works out to about one object per 3×10¹³ to 3×10¹⁶ m³, not "one per 10⁴ to 10⁵ m³". That is off by roughly 9 to 12 orders of magnitude. Rovelli and Vidotto's own figure is about one per 10,000 km³ (10¹³ m³), which fits the corrected number, not the English one. The title's "fixes the number density" also oversells a factor-of-1000 window. "Fully transparent" is just the hypothesis's own zero cross-section term restated as a sum.
- **FROM_WILD fails.** `Result` is a restatement of what the hypothesis puts in by hand, plus arithmetic:
  - Number density: if objects of Planck mass (between m_P and 10 m_P) make up at least 1% and at most 100% of ρ_DM, then N lies between ρ_DM/(1000 m_P) and ρ_DM/m_P. That is just dividing a mass density by the mass per object.
  - Hidden volume: the hypothesis assumes a volume of at least x⁴ l_P³ per remnant. Combining that with `macroscopic` (x ≥ 10⁶) gives the 10²⁴ factor. That is modelling input times a counting step.
  - Opacity = 0: this is the hypothesis's `remCross = 0`, summed. It is purely decorative.

  Nothing physical about tunnelling, white holes, or information storage is used. Swap in any stable, dark, Planck-mass relic with a stipulated volume and the same theorem holds. The `wNo` counterexample only shows that the hypothesis is not vacuous. It does not show that the result depends on the wild part.
- **NOVELTY: known.** The same number-density estimate (one Planck-scale white hole per about 10,000 km³, from the local dark-matter density) and the m⁴ lifetime / large-interior scaling are already in Rovelli and Vidotto 2018. A later paper argues that inflation severely limits how many remnants could exist today.
- **Verdict:** not worth keeping. It is a trivial unit conversion of the hypothesis, already in the source paper, and the English adds a numerical error.
- **Search:** "Rovelli Vidotto white hole remnants dark matter 10,000 cubic kilometers Planck mass density" (standard mode).

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v3)
- [ar5iv version](https://ar5iv.arxiv.org/html/1804.04147)
- [Source cited in the hypothesis (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872v2)
- [Closer look at white hole remnants (arXiv:2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [Planck stars, White Holes, Remnants and Planck-mass quasi-particles (arXiv:2407.09584)](https://arxiv.org/html/2407.09584v4)
