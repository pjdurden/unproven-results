# Antistars force cancelled baryon number among Milky Way stars and a minimum galactic gamma-ray luminosity

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [063-antistars-force-cancelled-baryon-number-among-milky-way-star-try3.lean](063-antistars-force-cancelled-baryon-number-among-milky-way-star-try3.lean)

## Result
Take the population of point sources inside the Milky Way. Two statements hold for it:

1. **Baryon cancellation.** The gross baryon content of these stars, Σ|B|, is larger than their net baryon number, ΣB, by at least 2. This means at least one full unit of baryon number among the galaxy's stars is cancelled by antibaryons. If every star were built from matter of one sign, the gap would be exactly 0.
2. **Annihilation floor.** Suppose every Milky Way source accretes ordinary interstellar matter at some rate of at least Ṁ₀ > 0. Then the total gamma-ray luminosity of the galaxy's stellar population is at least 2 f Ṁ₀ c². That is about f × 1.8 × 10¹⁷ W for each kg/s of accretion floor. A galaxy made only of matter stars can have any accretion floor and still give zero annihilation gamma rays.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with baryon number B_s < 0, born in a domain with η < 0.
2. s belongs to the Milky Way subpopulation (`mwSrc`) that the sums run over.
3. Every star contributes |B_t| − B_t ≥ 0 to the cancellation sum. For s, B_s ≤ −1, so |B_s| − B_s = −2B_s ≥ 2. A sum of nonnegative terms is at least any single term, which gives the bound of 2.
4. In every world, every source has nonnegative gamma luminosity. For antistars this is 2fṀc² with f > 0 and Ṁ ≥ 0. Ordinary stars give 0.
5. Because s is an antistar, the annihilation law gives L_γ(s) = 2 f Ṁ_s c². With Ṁ_s ≥ Ṁ₀ and f > 0, this is at least 2 f Ṁ₀ c².
6. All terms are nonnegative (step 4), so the galaxy's total luminosity is at least the luminosity of s.

## Why the hypothesis is needed
In `plainWorld` the only star has B = +1. Its cancellation sum is |1| − 1 = 0 < 2, so the first part of Result fails. More generally, in any world with no antibaryonic star in the Milky Way, every term |B| − B is 0. The total annihilation luminosity is then 0 whatever the accretion rates are.

```lean
/-- The Milky Way subpopulation of sources. -/
def mwSrc (w : World) : Finset (Fin w.nSrc) := by
  classical
  exact Finset.univ.filter (fun s => w.inMilkyWay s)

/-- (1) Gross minus net baryon number of Milky Way stars is at least 2, and
(2) a uniform accretion floor m > 0 on Milky Way sources forces total galactic
annihilation gamma luminosity of at least 2 f m c². -/
def Result (w : World) : Prop :=
  (2 : ℤ) ≤ ∑ s ∈ mwSrc w, (|w.baryonNumber s| - w.baryonNumber s) ∧
  ∀ m : ℝ, 0 < m → (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    2 * w.gammaFrac * m * lightSpeed ^ 2 ≤ ∑ s ∈ mwSrc w, w.gammaLum s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Most of the English matches Result. The arithmetic is right: 2c² ≈ 1.797×10¹⁷ J/kg. But the English adds a claim that is false and is not in Result. It says that if every star were built from matter of one sign, the gap Σ(|B|−B) would be exactly 0. That only holds when every star is matter. If every star is antimatter, the gap is 2Σ|B|, which is not 0. So the term doesn't measure "cancellation" between matter and antimatter. It just counts antibaryons. Calling it "baryon number cancelled by antibaryons" overstates what is proven. The English also leaves out that the accretion floor m applies only to sources inside the Milky Way, though that one is minor. Because of the false "one sign" claim, the answer is NO.
- **FROM_WILD.** Part (1) uses the hypothesis as a witness and nothing more. One s with B_s ≤ −1 gives |B_s|−B_s ≥ 2, and the other terms are ≥ 0 by plain integer arithmetic. Part (2) is the `annihilation` field written into the World structure, L_γ = 2fṀc² for B<0, applied to that same witness. The truly "wild" part is that an antimatter domain survived (η<0). It does no work: `inherit` already makes it equivalent to B<0, and the proof never uses it. Result is "there is an antistar" plus a modelling rule the authors chose, instantiated once. It says nothing new about patchy baryogenesis or antihelium.
- **NOVELTY.** The physics is the standard reason for searching for antistars. Interstellar matter accreting onto an antistar annihilates and gives L_γ ∝ Ṁc². Dupourqué, Tibaldo & von Ballmoos 2021 use exactly this idea, with Bondi–Hoyle accretion, to turn the 14 Fermi candidates into upper limits. Steigman/Cohen-era gamma-ray limits and the Dolgov et al. papers do the same. Part (1) is a trivial identity with no physics content.
- **Verdict:** not worth keeping. It instantiates the hypothesis inside a model whose axioms already contain the conclusion. The "baryon cancellation" framing is also misleading.
- **Search:** "antistar gamma-ray luminosity accretion interstellar matter annihilation Bondi Fermi constraints". Sources: [arXiv:2103.10073](https://arxiv.org/abs/2103.10073) (main paper), [ar5iv HTML of the same paper](https://ar5iv.arxiv.org/html/2103.10073), [arXiv:1401.7258](https://arxiv.org/pdf/1401.7258), [arXiv:2109.12699](https://arxiv.org/pdf/2109.12699), [arXiv:2205.14644](https://arxiv.org/pdf/2205.14644), [arXiv:1808.08961](https://arxiv.org/pdf/1808.08961), [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [arXiv:2608.10311](https://arxiv.org/pdf/2608.10311).
