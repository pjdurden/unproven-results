# A dipole in α gives one strongest direction, one weakest direction opposite it, and a mid-range value on the great circle between them

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [031-a-dipole-in-gives-one-strongest-direction-one-weakest-direct-try2.lean](031-a-dipole-in-gives-one-strongest-direction-one-weakest-direct-try2.lean)

## Result
If α varies as a true dipole, the sky has exactly one direction p where α is largest. Every other direction gives a strictly smaller α. The weakest coupling occurs only at the opposite direction −p, and every other direction gives a strictly larger α. On the great circle at 90° from p, α equals the average of its two extreme values: 2 α(n) = α(p) + α(−p).

The hypothesis says nothing about extrema. The strict uniqueness comes from the geometry of unit vectors. For a unit n ≠ p, |n − p|² = 2 − 2 n·p > 0, so n·p < 1.

## How it follows from the hypothesis
1. Helper lemmas: dot(−x, y) = −dot(x, y) and dot(x, −y) = −dot(x, y). It follows that −p is a unit vector whenever p is.
2. Strict alignment bound (`lt_one_of_ne`). Take unit vectors n ≠ p and suppose n·p ≥ 1. Then (n₀−p₀)² + (n₁−p₁)² + (n₂−p₂)² = 2 − 2 n·p ≤ 0. So each square is zero, each coordinate agrees, and n = p, a contradiction. Hence n·p < 1.
3. Applying step 2 to n and −p shows that n ≠ −p implies n·p > −1.
4. Core lemma. Suppose α(n) = α₀(1 + B n·p) with α₀ > 0, B > 0 and p a unit vector. For n ≠ p, step 2 gives α₀B(1 − n·p) > 0, so α(n) < α(p). For n ≠ −p, step 3 gives α₀B(n·p + 1) > 0, so α(−p) < α(n). When n·p = 0, α(n) = α₀, while α(p) + α(−p) = α₀(1+B) + α₀(1−B) = 2α₀.
5. Main theorem. Unpack the hypothesis to get α₀, A ≠ 0 and d. If A > 0, use p = d and B = A. If A < 0, use p = −d and B = −A. This works because A n·d = (−A) n·(−d). Either way, the core lemma applies.

## Why the hypothesis is needed
Take a world where α is constant (1/137 in every direction). For any unit vector p, −p is a different unit vector, because −p = p would force p·p = −p·p, giving 1 = −1. But α(−p) = α(p), so p is not a strict maximum. Result therefore fails. The whole result depends on a nonzero dipole amplitude: it is what singles out one direction and makes the extremes strict.

```lean
/-- There is a unique sky direction `p` of maximal fine-structure constant, the minimum
is attained uniquely at the antipode `-p`, and every direction at 90° from `p` sees
exactly the mean of the two extremes. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ p → w.alpha n < w.alpha p) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ -p → w.alpha (-p) < w.alpha n) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → dot n p = 0 → 2 * w.alpha n = w.alpha p + w.alpha (-p))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what Result says: a unique strict maximum at p, a unique strict minimum at −p, and 2α(n) = α(p) + α(−p) for every n with n·p = 0. It adds nothing. "The great circle between them" means the equator at 90° from p, and Result states exactly that set.
- **FROM_WILD.** The answer is no. Result is just geometry of the cosine. Hypothesis fixes α(n) = α₀(1 + A n·d), which is an affine function of n·d on the unit sphere. On the sphere, n·d takes its largest value of 1 only at n = d and its smallest value of −1 only at n = −d, and it equals 0 on the equator. Everything Result claims is that fact, flipped in sign when A < 0. None of the physics is used: c, ħ, ε₀ and `World.charge` play no part, and there is no link to varying chemistry or to failure of the equivalence principle.
  - The hypothesis is used only as a functional form, so this is a special case of "a nonzero linear function on S² has antipodal extrema and is at its mean value on the equator."
  - The "why the hypothesis is needed" section only shows that a constant function has no strict maximum. That is a fact about constant functions, not about varying α.
  - Lean checked it, but it says nothing new about physics. It is a property of the model Webb et al. fitted, re-derived from the definition.
- **NOVELTY.** This is known. The dipole model is defined as Δα/α = A cos Θ around a pole direction, and the largest and smallest values sit at the pole and anti-pole by construction. Webb et al. 2011 and King et al. 2012 report the pole at RA ≈ 17.3 h, Dec ≈ −61° and describe the antipodal structure. Later dipole tests, such as the 2015 supernova study, take the same geometry for granted.
- **Verdict.** Not worth keeping. It is a trivial restatement of the hypothesis's own functional form.

Sources:
- [Webb et al. 2010/2011, arXiv:1008.3907](https://arxiv.org/abs/1008.3907) ([ar5iv](https://ar5iv.labs.arxiv.org/html/1008.3907))
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Testing the dipole model with thermonuclear supernovae, arXiv:1412.3418](https://arxiv.org/pdf/1412.3418)
- [arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
