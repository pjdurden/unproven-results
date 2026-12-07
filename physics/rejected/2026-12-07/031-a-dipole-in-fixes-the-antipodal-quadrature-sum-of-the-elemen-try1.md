# A dipole in α fixes the antipodal quadrature sum of the elementary charge but not the charge itself

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [031-a-dipole-in-fixes-the-antipodal-quadrature-sum-of-the-elemen-try1.lean](031-a-dipole-in-fixes-the-antipodal-quadrature-sum-of-the-elemen-try1.lean)

## Result
Take a World where α follows a true sky dipole. Write e(n) for the elementary charge inferred along direction n, using e² = 4π ε₀ ħ c α(n). Then there is one positive constant K such that, for every sky direction n, e(n)² + e(−n)² = K. The charge read off along a single sight line does change across the sky, but this sum over a pair of opposite directions is the same everywhere. Also, at least one pair of opposite directions gives different values of e.

So a dipole in α leaves an exact invariant that any observer can test: the sum of squared charges from opposite points on the sky is the same in every direction, and it equals 8π ε₀ ħ c α₀. At the same time the charge itself differs between opposite directions.

## How it follows from the hypothesis
1. If n is a unit vector, then −n is a unit vector too (`unit_neg`), and (−n)·d = −(n·d) (`dot_neg`).
2. α is positive on unit directions, so the argument of the square root is positive. That gives e(n)² = 4π ε₀ ħ c α(n) exactly (`charge_sq`).
3. Put in the dipole form α(n) = α₀(1 + A n·d) and α(−n) = α₀(1 − A n·d). The dipole terms cancel in the sum, which leaves e(n)² + e(−n)² = 4π ε₀ ħ c · 2α₀ =: K. K is positive because every factor is positive.
4. Now look along the dipole axis, n = d. Suppose e(d) = e(−d). Squaring gives 4π ε₀ ħ c α₀ (1 + A) = 4π ε₀ ħ c α₀ (1 − A). So (4π ε₀ ħ c α₀)·A = 0. The first factor is positive, so A = 0, which contradicts A ≠ 0.

## Why the hypothesis is needed
In a world where α is the constant 1/137 in every direction, e(n) = e(−n) for every n. The second part of Result then fails, so Result is not true in every World. The first part also depends on the dipole: a general direction dependence of α, for example any even one such as 1 + n₀², gives antipodal sums that change across the sky. Only the antisymmetric dipole term cancels between opposite directions.

```lean
/-- The squared charges inferred from opposite directions always add to the same
positive constant K, yet the charge is not the same in some pair of opposite directions. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
    ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **MATCH: NO.** Result only says that some K > 0 exists. The English also says K equals 8π ε₀ ħ c α₀ and calls this "an exact invariant that any observer can test." Lean does not state or prove either claim. The rest of the English matches Result.
- **FROM_WILD: NO.** Result just restates the hypothesis with one definition applied:
  - `World.charge` defines e² as a fixed positive constant times α. So Result is "α(n) + α(−n) is constant, and α(d) ≠ α(−d)," scaled by 4π ε₀ ħ c.
  - Both facts are built into the formula α₀(1 + A n·d). cos θ is odd under n → −n, so the dipole term cancels in the antipodal sum. A ≠ 0 means the two ends of the axis differ.
  - The physics content is zero. Nothing here concerns whether α actually varies (the wild part). The only physical step is reading a change in α as a change in e, with ħ, c and ε₀ held fixed. That is a modelling choice, not a result, and the convention-dependence of a dimensionful constant like e is exactly the thing a physicist would object to.
  - The "invariant" is also not testable as stated. It holds only if α is an exact pure dipole. Real fits include a monopole term m and higher multipoles, and an even part breaks the invariant.
  - The proof's own "Why the hypothesis is needed" section concedes that only the antisymmetric term cancels. That confirms the result is a special case of the dipole form.
- **NOVELTY: KNOWN.** Webb et al. (2010) fit Δα/α = A cos Θ + m. The fact that an antipodal average removes a cos Θ term and keeps the monopole is standard and implicit in any dipole-plus-monopole fit. King et al. (2012) explicitly compare dipole and monopole models. I ran one search, which turned up nothing stating this as a new invariant, and nothing like that is needed: it is elementary.
- **Verdict:** Not worth keeping.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907) ([ar5iv](https://ar5iv.arxiv.org/html/1008.3907))
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Pinho & Martins 2016, arXiv:1603.04498](https://arxiv.org/pdf/1603.04498)
- [arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
