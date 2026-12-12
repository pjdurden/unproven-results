# A dipole in α makes the antipodal average of the elementary charge biased low

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [031-a-dipole-in-makes-the-antipodal-average-of-the-elementary-ch-try3.lean](031-a-dipole-in-makes-the-antipodal-average-of-the-elementary-ch-try3.lean)

## Result
Let α vary across the sky as a dipole, α(n) = α₀(1 + A n·d) with A ≠ 0. Read off the elementary charge in each direction from e(n) = √(4π ε₀ ħ c α(n)). Then there is a single charge scale E > 0 with three properties:

1. For every sightline n, the quadratic mean of the charges seen in opposite directions is exactly E: e(n)² + e(−n)² = 2E².
2. The ordinary average of the two charges never exceeds E: e(n) + e(−n) ≤ 2E.
3. In some direction the ordinary average falls strictly below E: e(n) + e(−n) < 2E.

So suppose an observer estimates e by averaging the charges inferred from two opposite patches of sky. In every direction they get a number no larger than the true charge scale E. Along some direction they underestimate it outright. The map from α to e is a square root, and that turns a symmetric dipole in α into a one-sided bias in e.

## How it follows from the hypothesis
1. Write K = 4π ε₀ ħ c > 0. For a unit n, the quantity under the square root is positive, so e(n)² = K α(n).
2. Negating a direction gives another unit vector, and (−n)·d = −(n·d). With the dipole form this gives α(n) + α(−n) = 2α₀ for every unit n. Opposite sightlines always average to α₀.
3. Set E = √(K α₀). Then E > 0 and E² = K α₀. Steps 1 and 2 give e(n)² + e(−n)² = K(α(n) + α(−n)) = 2E². This is claim 1.
4. Write a = e(n) and b = e(−n), so a, b ≥ 0. Then (a+b)² = 2(a² + b²) − (a−b)² ≤ 4E², and so a + b ≤ 2E. This is claim 2.
5. Take n = d. Then e(d)² = Kα₀(1+A) and e(−d)² = Kα₀(1−A). If e(d) = e(−d), these would be equal, forcing 2Kα₀A = 0. That is impossible because K, α₀ > 0 and A ≠ 0. So (e(d) − e(−d))² > 0, and the identity in step 4 gives e(d) + e(−d) < 2E. This is claim 3.

## Why the hypothesis is needed
Claim 3 can only hold if α actually differs between some pair of opposite directions. Take a world where α is the same everywhere (α = 1/137). There e(n) = e(−n) = s in every direction. Claim 1 then forces s = E, so the antipodal average equals E exactly and claim 3 fails. A strictly nonzero dipole amplitude is what creates the bias. The dipole form is also what makes the quadratic mean in claim 1 the same in all directions.

```lean
/-- Every pair of opposite sightlines has the same quadratic-mean charge `E`, the
arithmetic mean of the pair never exceeds `E`, and along some sightline it is strictly
below `E`. -/
def Result (w : World) : Prop :=
  ∃ E : ℝ, 0 < E ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * E ^ 2) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n + w.charge (-n) ≤ 2 * E) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n + w.charge (-n) < 2 * E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **Match.** The three numbered claims in the English say the same thing as the three conjuncts of `Result`. Two small overreaches, neither enough to fail it. First, the English calls E "the true charge scale", but in `Result` E is just some number that exists. Second, it describes an "observer estimating e", and nothing in the formal statement models measurement or estimation.

**From wild.** The result is the QM–AM inequality (the arithmetic mean is at most the quadratic mean, a case of Jensen's inequality for the concave √) applied to any α whose antipodal mean is constant and that is not antipodally symmetric. The dipole is used only to make α(n) + α(−n) constant and to make α(d) ≠ α(−d). Any non-constant α with an odd part would give claims 2 and 3. So the content is textbook math attached to the hypothesis, not a physical consequence of it.

It is also physically empty, for two reasons:
- **e varying is a convention, not an observation.** The Webb et al. measurement concerns the dimensionless α only. Putting the whole variation into e while holding ħ, c and ε₀ fixed is a unit choice, so "e(n)" is a modelling artefact, not something you could measure.
- **Nobody averages e this way.** The "bias" exists only because someone takes a linear average of a nonlinear function of α. Average α itself (what is actually measured) and there is no bias at all: the hypothesis itself gives α(n) + α(−n) = 2α₀ exactly.

No consequence for the equivalence principle, chemistry or observation follows. Claim 3 does need A ≠ 0, but that is about the weakest possible use of the wild part ("α is not constant ⇒ √α is not constant ⇒ strict Jensen"). This is decorative use, so the answer is NO.

**Novelty.** I ran one search: fine-structure constant dipole + elementary charge + square-root/antipodal-average/Jensen bias. It returned only standard α-dipole literature (Webb/King et al., the VLT/UVES analyses) and nothing stating this exact inequality. It is NOT FOUND only because it is too trivial to publish: this is Jensen's inequality for √, which is textbook. Verdict: not worth keeping.

Sources:
- [Searching for variations in α and μ using quasar absorption lines (arXiv:1202.6365)](https://arxiv.org/pdf/1202.6365)
- [Spatial variation in the fine-structure constant: new results from VLT/UVES (arXiv:1202.4758)](https://arxiv.org/pdf/1202.4758)
- [A new analysis of fine-structure constant measurements and modelling errors (arXiv:1510.02536)](https://arxiv.org/pdf/1510.02536)
- [Implication of spatial and temporal variations of the fine-structure constant (arXiv:1504.02050)](https://arxiv.org/pdf/1504.02050)
- [Fine-structure constant, Wikipedia](https://www.wikipedia.org/wiki/Sommerfeld_constant)
