# A dipole in α rules out any monopole-plus-dipole sky map of the elementary charge

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [031-a-dipole-in-rules-out-any-monopole-plus-dipole-sky-map-of-th-try3.lean](031-a-dipole-in-rules-out-any-monopole-plus-dipole-sky-map-of-th-try3.lean)

## Result

Suppose the fine-structure constant follows a true dipole across the sky, with ħ, c and ε₀ held fixed. Then the elementary charge e(n) implied along each sightline cannot be written as a constant plus a dipole, e(n) = e₀ + n·b, for any e₀ and any vector b.

This rules out two descriptions at once. One is a constant e (the case b = 0). The other is a dipole in e. So an e-map built from the α-dipole must contain higher multipoles: varying α across the sky means e varies too, and not as a dipole. Fitting a dipole to α and fitting a dipole to e are therefore incompatible. They cannot both describe the same sky exactly.

## How it follows from the hypothesis

1. Let K = 4π ε₀ ħ c, which is positive. Wherever α(n) > 0, the definition of the charge gives e(n)² = K α(n) (lemma `charge_sq`).
2. Assume, for contradiction, that e(n) = e₀ + n·b on every unit direction. The hypothesis gives α(n) = α₀(1 + A n·d). Together: (e₀ + n·b)² = K α₀ (1 + A n·d) for every unit n.
3. Write the same identity for the opposite direction −n, which is also a unit vector. Adding the two equations gives (n·b)² = K α₀ − e₀², the same value for every direction. Subtracting them gives 2 e₀ (n·b) = K α₀ A (n·d).
4. Apply step 3's first equation to the unit directions (1,0,0), (0,1,0) and (3/5,4/5,0). This gives b₀² = b₁² = (3/5 b₀ + 4/5 b₁)² = c, where c = K α₀ − e₀². Expanding the third equation forces b₀ b₁ = 0. Then c² = b₀² b₁² = 0, so c = 0.
5. So (n·b)² = 0 for every unit n. In particular d·b = 0.
6. Put n = d in the subtraction identity from step 3, using d·d = 1. This gives 0 = K α₀ A. But K > 0, α₀ > 0 and A ≠ 0, so that is a contradiction.

## Why the hypothesis is needed

Take the world where α is the same constant (1/137) in every direction. Then e(n) = √(4π/137) everywhere. That is a monopole plus a zero dipole (b = 0), so the Result fails there (theorem `needs`).

The proof relies on the dipole amplitude being nonzero: it is the A ≠ 0 in step 6 that breaks the would-be e-dipole fit. The argument also needs the square-root link between α and e. With a constant α, every step except step 6 goes through, and nothing contradicts the fit.

```lean
/-- The elementary charge inferred across the sky is not a monopole plus a dipole:
no constant e₀ and vector b give e(n) = e₀ + n · b on every unit direction. -/
def Result (w : World) : Prop :=
  ¬ ∃ e0 : ℝ, ∃ b : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n = e0 + dot n b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English headline says that for every e₀ and every vector b, e(n) ≠ e₀ + n·b on some unit direction. That is exactly `Result`. The other English claims follow directly from it: the b = 0 case rules out a constant e, a pure dipole in e is also ruled out, and so the e-map has higher multipoles. "ħ, c, ε₀ held fixed" matches the `World` structure. The English adds nothing that `Result` does not support.

**FROM_WILD: NO.** The physics claim (Webb's α-dipole) does almost no work. The result is a basic fact about the square root:

- **It's plain maths.** On the unit sphere, √(a + k·(n·d)) with k ≠ 0 is never an affine function e₀ + n·b. Squaring an affine function produces a quadrupole term (n·b)², and a nonconstant affine function cannot contain one. Steps 3–6 of the proof just verify this. Any nonconstant affine α would give the same result. The hypothesis only supplies "α is affine in n·d and not constant." The empirical content (the 4σ detection, the axis, A ~ 10⁻⁶–10⁻⁵, the redshift dependence that the Lean model drops) is never used.
- **The "higher multipoles" come from the model, not from nature.** They exist only because the model defines e as ∝ √α with ħ, c and ε₀ held fixed. That is a convention, not physics. Only the dimensionless α can be measured. Saying that α varies because e varies, rather than because ħ or c varies, has no meaning independent of the choice of units. Duff makes this point in hep-th/0208093 (Moffat disputes it in hep-th/0208109). Pick a different convention, for example ε₀ varying, and e can be anything, including exactly a dipole.
- **The effect is physically negligible.** With A ~ 10⁻⁵, e ≈ √(Kα₀)·(1 + (A/2)·(n·d) − (A²/8)·(n·d)² + …). The quadrupole part is ~10⁻¹¹, far below any measurement. So the English claim that "fitting a dipole to α and fitting a dipole to e are incompatible" is true only for exact fits. Observationally both fits describe the same sky to within any achievable precision.
- **The hypothesis is used by instantiation.** The proof needs only one consequence: α is a nonconstant affine function of n·d. That is a restatement of the hypothesis, not a deep use of it.

**NOVELTY.** I found no paper that states "an α-dipole implies e is not a monopole plus a dipole." Two searches: Webb dipole / varying e / higher multipoles, and Duff on whether varying e or c is meaningful. I'm reporting NOT FOUND because no paper says it, not because it is new. It is a homework-level fact about √ on S² plus a unit convention, which is likely why nobody published it. Related sources:
- Webb et al. 2010, the dipole model: https://arxiv.org/abs/1008.3907
- Duff, dimensionful constants are conventions: https://arxiv.org/abs/hep-th/0208093
- Moffat, rebuttal: https://arxiv.org/abs/hep-th/0208109
- Varying-α / varying-charge theories: https://arxiv.org/pdf/hep-th/0509093
- Physics World coverage: https://physicsworld.com/a/alpha-might-vary-across-the-un/
- Possible variation of universal constants: https://arxiv.org/pdf/0708.2551

**Verdict:** don't keep it. The theorem is correctly formalised and the English matches it. But it is the nonlinearity of √ dressed up as cosmology. It depends on the unit convention, it is unmeasurably small for any realistic A, and it does not test Webb's claim.
