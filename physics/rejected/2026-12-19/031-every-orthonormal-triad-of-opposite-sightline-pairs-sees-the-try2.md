# Every orthonormal triad of opposite sightline pairs sees the same nonzero α anisotropy ratio, and it is below 1/9

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [031-every-orthonormal-triad-of-opposite-sightline-pairs-sees-the-try2.lean](031-every-orthonormal-triad-of-opposite-sightline-pairs-sees-the-try2.lean)

## Result

Take any orthonormal triad of sky directions e₁, e₂, e₃. This is how an observer could aim three orthogonal pairs of opposite sightlines. Define two quantities:

- D(e) = Σᵢ (α(eᵢ) − α(−eᵢ))², the summed squared differences between opposite directions.
- S(e) = Σᵢ (α(eᵢ) + α(−eᵢ)), the summed values over all six directions.

There is a single constant K with 0 < K < 1/9 such that D(e) = K · S(e)² for every orthonormal triad. This means three things:

1. The ratio D/S² is the same however the triad is oriented.
2. No orientation is blind: every orthogonal set of opposite sightline pairs detects anisotropy.
3. The ratio is always below 1/9.

## How it follows from the hypothesis

1. On unit directions, α(n) = α₀(1 + A n·d), with α₀ > 0, A ≠ 0 and d a unit vector. The vector −n is also a unit vector, and (−n)·d = −(n·d).
2. α is positive at d and at −d, so α₀(1 + A) > 0 and α₀(1 − A) > 0. Since α₀ > 0, both 1 + A and 1 − A are positive, so A² < 1.
3. For each eᵢ in the triad:
   - α(eᵢ) − α(−eᵢ) = 2α₀A(eᵢ·d)
   - α(eᵢ) + α(−eᵢ) = 2α₀

   So S(e) = 6α₀ and D(e) = 4α₀²A² Σᵢ (eᵢ·d)².
4. Parseval for orthonormal triads gives Σᵢ (eᵢ·d)² = d·d = 1. Proof: let M be the matrix whose rows are the eᵢ. Orthonormal rows give M Mᵀ = 1. For square matrices a right inverse is also a left inverse, so Mᵀ M = 1 and the columns are orthonormal too. Expanding Σᵢ (eᵢ·d)² gives a linear combination of these column relations.
5. Therefore D(e) = 4α₀²A² = (A²/9)(6α₀)², so D(e) = K · S(e)² with K = A²/9. K > 0 because A ≠ 0, and K < 1/9 by step 2.

## Why the hypothesis is needed

Take a World where α is the same in every direction. Then D(e) = 0 while S(e) = 6/137 ≠ 0, so no positive K works.

A general anisotropic α also fails. Its ratio usually depends on how the triad is oriented, and some triad may see no difference at all. The ratio is fixed and never zero only because α has the dipole form and Parseval applies. Positivity of α is what keeps the ratio below 1/9.

```lean
/-- `e` is an orthonormal triad of directions (three orthogonal pairs of sightlines). -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Sum over the triad of squared differences of α between opposite directions. -/
def antiDiff (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Sum over the triad of α in each direction plus α in the opposite direction. -/
def antiSum (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) + w.alpha (-(e i)))

/-- The anisotropy ratio antiDiff / antiSum² is the same for every orthonormal triad,
strictly positive, and below 1/9. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ K < 1 / 9 ∧
    ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → antiDiff w e = K * (antiSum w e) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Recommendation: don't keep it.** The proof is correct, but the result is a fact about linear functions on the sphere. It isn't physics that follows from α varying.

**Match.** The English says the same thing as `Result`: one K with 0 < K < 1/9 such that D(e) = K·S(e)² for every orthonormal frame. Saying "no orientation is blind" adds nothing to the Lean statement. Frame vectors are unit vectors and the World makes α positive on them, so S(e) > 0. With K > 0, that forces D(e) > 0.

**Why FROM_WILD is NO:**
- **The only input is the assumed formula.** The proof needs nothing beyond α(n) = α₀(1 + A n·d) plus Parseval. Any function of that shape satisfies D = (A²/9)S², whether it describes α, the CMB temperature or a radio-source count. The fact that α is a constant of nature never enters the argument.
- **It's a restatement.** D/S² = A²/9 just recovers the squared amplitude A² that the hypothesis already contains. "The same for every triad" is the standard fact that dipole (ℓ = 1) power doesn't change under rotation. "Never zero" is just A ≠ 0, which is assumed.
- **The 1/9 bound comes from the model, not the claim.** It follows from the World's rule that α > 0, which gives |A| < 1. For the real Webb dipole, A is about 10⁻⁵, so K is about 10⁻¹¹ and the bound says nothing. Nothing in the data or the claim supports it.
- **Decorative parts.** `c`, `hbar`, `eps0` and `World.charge` are never used. The Result says nothing about chemistry, life or the equivalence principle, which is what made the hypothesis wild.
- **No test.** Measuring D/S² from three orthogonal pairs of opposite sightlines just fits a pure dipole. It can't separate a real α dipole from a systematic error that has the same dipole shape, and Webb et al. themselves flag systematics as the main worry.

**Novelty.** I ran one web search for this antipodal-pair, orthogonal-triad, sum-of-squares formulation and didn't find it stated in that form. The results were the original dipole fits, the updated constraints and Planck's estimator-based α constraints. The content, though, is standard: the ℓ = 1 power of a spherical-harmonic expansion doesn't depend on rotation, which is Parseval for an orthonormal basis. And fitting Δα/α = A cos Θ + m is exactly what the original papers do. I'm marking it KNOWN because the content is textbook, not because I found this exact statement in print.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [King et al., Spatial variation, VLT/UVES (arXiv:1202.4758)](https://arxiv.org/pdf/1202.4758)
- [Updated constraints on spatial variations of α (arXiv:1603.04498)](https://arxiv.org/pdf/1603.04498)
- [Planck intermediate results XXIV (arXiv:1406.7482)](https://arxiv.org/pdf/1406.7482)
- [Bayesian model selection on the quasar dataset (arXiv:1207.6223)](https://arxiv.org/pdf/1207.6223)
