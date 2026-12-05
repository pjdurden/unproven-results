# A sky dipole in α makes the elementary charge depend on direction, while e² summed over opposite directions stays the same everywhere

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-elementary-charge-depend-on-direct-try1.lean](031-a-sky-dipole-in-makes-the-elementary-charge-depend-on-direct-try1.lean)

## Result
Assume the fine-structure constant follows a true dipole across the sky. Take the elementary charge e(n) implied in each direction n by α = e²/(4π ε₀ ħ c). Two things then follow:

1. The charge depends on direction. There are two sky directions in which the inferred elementary charge differs.
2. Pairs of opposite directions balance out. The sum e(n)² + e(−n)² has the same value K for every direction n. That value is K = 8π ε₀ ħ c α₀, which is fixed by the sky-mean α₀ alone.

So the charge varies across the sky, but its square is antisymmetric around one isotropic value. Any measurement that averages over antipodal sightlines would see a constant charge.

## How it follows from the hypothesis
1. (`isUnit3_neg`) If n is a unit vector, so is −n.
2. (`wdot_neg`) The dot product is linear, so (−n)·d = −(n·d).
3. (`charge_sq_eq`) On unit directions, ε₀, ħ, c and α(n) are all positive. The square root therefore undoes itself: e(n)² = 4π ε₀ ħ c α(n).
4. (`main`, first part) Put the dipole form into steps 3 and 2: e(n)² + e(−n)² = k α₀(1 + A n·d) + k α₀(1 − A n·d) = 2k α₀, where k = 4π ε₀ ħ c. The dipole term cancels, and n drops out.
5. (`main`, second part) Suppose e(d) = e(−d), where d is the dipole axis. Squaring and using step 3 gives k α₀(1 + A) = k α₀(1 − A), so k α₀ A = 0. But k > 0, α₀ > 0 and A ≠ 0, which is a contradiction. So the charge differs between the two poles of the axis.

## Why the hypothesis is needed
Take a world where α is the same constant in every direction. Then e(n) is one fixed square root, the same everywhere, so no two directions give different charges and the Result fails. Without the dipole, nothing forces the charge to depend on direction. The exact antipodal balance is also specific to the dipole: a profile such as α(n) = α₀(1 + n₀²) varies across the sky, but its antipodal sum is not constant.

```lean
/-- The elementary charge is anisotropic, yet e(n)² + e(-n)² is the same for every
sky direction n. -/
def Result (w : World) : Prop :=
  (∃ K : ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
  ∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧ w.charge n ≠ w.charge m
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails for three reasons.**
  - The English gives a specific value, K = 8π ε₀ ħ c α₀. `Result` only says some K exists, so the English claims more than the theorem.
  - The English says "Any measurement that averages over antipodal sightlines would see a constant charge." `Result` does not say this, and it is false for e itself. Because e = √(kα), the average (e(n)+e(−n))/2 still depends on n when A ≠ 0. Only the average of e² is constant.
  - "Its square is antisymmetric around one isotropic value" is loose wording that the theorem does not state.
- **FROM_WILD fails because nothing new follows from the hypothesis.** The model defines e(n)² as k·α(n) with k > 0. So `Result` is the hypothesis rescaled by a positive constant, plus a simple fact about any dipole: its cos θ term is odd under n → −n, so it cancels in antipodal pairs. The first part follows from that fact. The second part, that e is anisotropic, just repeats A ≠ 0 after a monotone function is applied. The physics of Webb et al. plays no part. Any function of the form α₀(1 + A n·d) gives the same result, whatever it represents. Calling this an "elementary charge" adds nothing, because ε₀, ħ and c are fixed by assumption. The model also silently assumes that all of the variation in α comes from e. That is a choice of units, not a physical consequence.
- **NOVELTY: KNOWN.** The standard fit is Δα/α = A + B cos θ (King et al. 2012). There the monopole A is exactly the antipodal average and the dipole term is odd. The antipodal cancellation is just how a monopole-plus-dipole decomposition is defined. The relation α ∝ e² is textbook. I found no source that states the "e² antipodal sum" form, but it is a trivial rewording of known material.
- **Verdict:** Not worth keeping. It is a definitional restatement, and the English overclaims.
- **Search:** "fine-structure constant dipole antipodal average monopole Webb King 2012 spatial variation alpha dipole fit"
  - https://arxiv.org/abs/1202.4758 (King et al. 2012, monopole+dipole fit)
  - https://www.aanda.org/10.1051/0004-6361/201219286
  - https://arxiv.org/abs/1008.3907 (Webb et al. 2010)

Sources:
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [A&A 10.1051/0004-6361/201219286](https://www.aanda.org/10.1051/0004-6361/201219286)
- [King, Royal Society of NSW proceedings](https://www.royalsoc.org.au/wp-content/uploads/2024/09/143_King.pdf)
