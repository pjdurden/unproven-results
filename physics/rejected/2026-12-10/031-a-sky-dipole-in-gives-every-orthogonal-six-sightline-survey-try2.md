# A sky dipole in α gives every orthogonal six-sightline survey the same nonzero signal, and that signal is smaller than the mean α squared

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-every-orthogonal-six-sightline-survey-try2.lean](031-a-sky-dipole-in-gives-every-orthogonal-six-sightline-survey-try2.lean)

## Result
Choose three mutually orthogonal sky axes and measure the fine-structure constant at both ends of each one, for six sightlines in total. For each axis, square the difference α(eᵢ) − α(−eᵢ), then add the three squares. Call this sum the antipodal power of the survey. If α follows a true sky dipole, two things hold:

1. The antipodal power is a single positive number P that does not depend on how the axes are chosen. No survey orientation misses the effect, and no orientation sees it more strongly than another.
2. For every sky direction n, P is strictly smaller than (α(n) + α(−n))². So the anisotropy seen by any orthogonal survey stays below the isotropic part of α.

Part 2 comes from combining the dipole form with the fact that α is positive in every direction.

## How it follows from the hypothesis
1. Reflection identities. dot(−x, y) = −dot(x, y), and −x is a unit vector whenever x is one (`dot_neg_left`, `neg_unit`).
2. Completeness of an orthonormal frame. Put the frame vectors into a matrix E. Orthonormality means E Eᵀ = 1. Because E is square, this gives Eᵀ E = 1, which is the column relation Σᵢ eᵢⱼ eᵢₖ = δⱼₖ. It follows that Σᵢ (eᵢ · d)² = d · d for every vector d (`frame_sum`).
3. Antipodal differences isolate the dipole. With α(n) = α₀(1 + A n·d), the monopole term cancels and α(eᵢ) − α(−eᵢ) = 2α₀A(eᵢ·d).
4. Frame independence. Steps 2 and 3, together with d·d = 1, give antipodal power = 4α₀²A²Σᵢ(eᵢ·d)² = 4α₀²A². Since α₀ > 0 and A ≠ 0, P is positive.
5. Amplitude bound. α is positive at d and at −d, so α₀(1 + A) > 0 and α₀(1 − A) > 0. Together these force A² < 1.
6. Comparison with the monopole. For every unit n, α(n) + α(−n) = 2α₀. So P = 4α₀²A² < 4α₀² = (α(n) + α(−n))².

## Why the hypothesis is needed
If α is the same in every direction, every antipodal difference is zero. Every survey then has antipodal power 0, so no positive P exists and the Result fails (`needs`). The nonzero dipole amplitude A is what makes P positive. The exact dipole form, through the completeness relation in step 2, is what makes P the same for every frame. Applying the positivity of α over the whole sky to the dipole form is what gives the bound P < (α(n) + α(−n))².

```lean
/-- An orthonormal frame of three sky axes. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Sum over the three axes of the squared antipodal difference of α. -/
def antipodalPower (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Every orthogonal six-sightline survey sees the same strictly positive antipodal
power P, and P is below the square of every antipodal sum of α. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ (∀ e, IsFrame e → antipodalPower w e = P) ∧
    ∀ n : Fin 3 → ℝ, IsUnit3 n → P < (w.alpha n + w.alpha (-n)) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The title says the signal is "smaller than the mean α squared." In Lean, Result says P < (α(n)+α(−n))², and under the dipole form that equals (2α₀)² = 4α₀². Mean α squared would be α₀². What follows is P = 4α₀²A² < 4α₀², which gives |A| < 1. The title's claim, 4α₀²A² < α₀², would need |A| < 1/2, and the hypothesis doesn't give that. So the title overclaims by a factor of 4. The body's own wording, "below the isotropic part of α," is also loose in the same way. The numbered body statements do match Result.
- **FROM_WILD:** Result is basic geometry of an ℓ=1 function on the sphere, and it doesn't touch the physics.
  - (a) The antipodal difference picks out the odd (dipole) part.
  - (b) For an orthonormal frame, Σ(eᵢ·d)² = |d|². This is Parseval, the rotational invariance of dipole power, standard in CMB C₁ analysis.
  - (c) P > 0 is just A ≠ 0 restated.
  - (d) The bound P < 4α₀² comes from |A| < 1, which follows only from the modelling assumption that α > 0 on the whole sky. That positivity is a property of the model, not of Webb's claim.
  
  The hypothesis is used, but only as a parametric form. The same theorem holds for any positive function that has a pure dipole term, whatever the physical meaning. Nothing in it relies on the wild part (α varying in nature, chemistry differing, the equivalence principle failing). `World.charge`, c, ħ and ε₀ are decorative and never used.
- **NOVELTY:** Frame-invariance of dipole power and |A| < 1 for a positive dipole-plus-monopole field are textbook spherical-harmonic facts. Webb and King fit α₀(1 + A cos θ) directly. I didn't find this exact "six-sightline antipodal power" statistic written up, but it's a trivial repackaging of known mathematics, so I call it KNOWN in substance.
- **Verdict:** Not worth keeping, because the headline is wrong and the content is generic dipole geometry.
- **Searches:** one query: "fine-structure constant dipole antipodal difference rotationally invariant dipole amplitude α(n)=α0(1+A cos θ) Webb King". Sources:
  - [arXiv 1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
  - [arXiv 1202.4758 (King et al. 2012)](https://arxiv.org/abs/1202.4758)
  - [Cosmology Intertwined review, arXiv 2203.06142](https://arxiv.org/pdf/2203.06142)
