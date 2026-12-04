# Under a dipole in α, the charge differs between opposite sky directions, but the sum of their squared charges is the same for every direction

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [031-under-a-dipole-in-the-charge-differs-between-opposite-sky-di-try1.lean](031-under-a-dipole-in-the-charge-differs-between-opposite-sky-di-try1.lean)

## Result
Suppose α follows a true dipole across the sky. Write e(n) for the elementary charge inferred in sky direction n, using α = e²/(4π ε₀ ħ c). Then two things hold:

1. **Antipodal sum rule.** For any two unit directions n and m, e(n)² + e(−n)² = e(m)² + e(−m)². The sum of the squared charges seen in two opposite directions is the same for every pair of opposite directions.
2. **Anisotropy.** There are two directions where the charge is different.

So the variation in charge is purely odd under reversing the direction. Each opposite pair balances out to the same isotropic total, but individual directions differ.

## How it follows from the hypothesis
1. `unit3_neg`: if n is a unit vector, so is −n.
2. `wdot_neg_left`: (−n)·d = −(n·d).
3. `charge_sq_eq`: for a unit n, e(n)² = 4π ε₀ ħ c α(n). This uses the fact that the expression under the square root is positive, because each constant and α(n) is positive.
4. Sum rule: replace each squared charge using step 3, then apply the dipole form α(±n) = α₀(1 ± A n·d). The A terms cancel in pairs, so e(n)² + e(−n)² = 2·4π ε₀ ħ c α₀ for every n. The right-hand side does not depend on n.
5. Anisotropy: assume e(d) = e(−d) and square both sides. Step 3 then gives K α₀(1 + A) = K α₀(1 − A), where K = 4π ε₀ ħ c. That means K α₀ A = 0. This is impossible because K > 0, α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Consider a world where α has the same value in every direction. There, the charge is the same in every direction, so part 2 of the Result fails. The nonzero dipole amplitude is what makes the charge differ between directions. The exact dipole form is what makes the variation cancel in every opposite pair.

```lean
/-- Under a dipole: the sum of squared charges in opposite directions is the same
for every direction, yet the charge itself differs between some two directions. -/
def Result (w : World) : Prop :=
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2) ∧
  (∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧ w.charge n ≠ w.charge m)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English says more than Result.** The headline says "the charge differs between opposite sky directions." Result only says that two directions exist where the charge differs, and it never says they are opposite. The proof happens to use d and −d, but the theorem statement does not. The prose also says "the variation in charge is purely odd under reversing the direction." That is false. e(n) = √(Kα₀(1 + A n·d)) is not odd about any isotropic value. Only e² (that is, α) has a purely odd varying part. So the English overclaims on two points.
- **FROM_WILD fails because both parts are just the definition of a dipole after one algebra step.**
  - Part 1 (the sum rule): e² = Kα, and α is affine in n·d. The first harmonic cancels between antipodes, which is the definition of a monopole-plus-dipole profile. That is basic maths about the ℓ=1 harmonic, not physics.
  - Part 2 (anisotropy): this is A ≠ 0 restated through a strictly monotone map (square root).
  - Converting α to e changes nothing. The "charge" is defined by fixing c, ħ and ε₀ and pushing all the variation into e. That is a modelling convention. α is dimensionless, and attributing its variation to e has no physical content.
  - There are no new observables, no testable consequence, and no link to the equivalence principle or chemistry. The wild part of the hypothesis is used only as a formula to substitute in.
- **NOVELTY: KNOWN.** Webb et al. and King et al. fit Δα/α = A cos θ + m, a monopole plus a dipole. The statement that each antipodal pair averages to the monopole is built into that model, and it is standard ℓ=1 harmonic behaviour. The search query was "Webb King 2011 spatial variation fine structure constant dipole monopole".
- **Extra objections to the formalisation:**
  - Hypothesis does not require |A| < 1. With |A| > 1 it would contradict alpha_pos on unit vectors, so any World satisfying Hypothesis implicitly has |A| < 1. That is harmless but untidy.
  - The real data fit a dipole that grows with redshift or lookback distance, not one that depends on direction alone. The model drops that feature.
- **Verdict:** don't keep it. It is a trivial reformulation that overclaims.

Sources:
- [Webb et al., arXiv:1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [Webb et al. 2011, PRL (ADS)](https://ui.adsabs.harvard.edu/abs/2011PhRvL.107s1101W)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- [Testing the dipole model with SNe Ia, arXiv:1412.3418](https://arxiv.org/pdf/1412.3418)
