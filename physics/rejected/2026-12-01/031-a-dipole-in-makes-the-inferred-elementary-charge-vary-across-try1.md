# A dipole in α makes the inferred elementary charge vary across the sky, while e² summed over antipodal directions stays the same in every direction

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [031-a-dipole-in-makes-the-inferred-elementary-charge-vary-across-try1.lean](031-a-dipole-in-makes-the-inferred-elementary-charge-vary-across-try1.lean)

## Result
In any world where the hypothesis holds, the elementary charge e(n) = √(4π ε₀ ħ c α(n)) inferred along a line of sight has two properties:

1. **It is anisotropic.** There are two sky directions in which observers infer different elementary charges, even though c, ħ and ε₀ are the same everywhere.
2. **It obeys an antipodal sum rule.** For every pair of unit directions n and m, e(n)² + e(−n)² = e(m)² + e(−m)². So e² averaged over opposite points of the sky is the same in every direction, even though e² itself is not.

An observer can test this directly. If one antipodal pair gives a different e² sum from another pair, the anisotropy is not a pure dipole.

## How it follows from the hypothesis
1. **Antipodes are on the sphere** (`neg_unit`). If n is a unit vector, so is −n.
2. **The dot product flips sign** (`dot_neg`). For any d, (−n)·d = −(n·d).
3. **Squaring removes the square root** (`charge_sq`). On unit directions, α(n) > 0 and ε₀, ħ, c > 0, so the expression under the root is positive. That gives e(n)² = 4π ε₀ ħ c α(n).
4. **Anisotropy.** Take n = d and m = −d, where d is the dipole axis. Then α(d) = α₀(1 + A) and α(−d) = α₀(1 − A). Suppose e(d) = e(−d). Squaring both and using step 3 gives K α₀ A = 0, where K = 4π ε₀ ħ c > 0. Since K α₀ > 0, this forces A = 0, which contradicts A ≠ 0.
5. **Sum rule.** By steps 2 and 3, e(n)² + e(−n)² = K α₀(1 + A n·d) + K α₀(1 − A n·d) = 2K α₀. The right-hand side does not depend on n, so it is the same for every pair n, m.

## Why the hypothesis is needed
Take a world where α = 1/137 in every direction, the isotropic universe of standard physics. There the inferred charge is the same in all directions, so the first part of the Result fails. Without a nonzero dipole there is no direction in which the charge differs. The sum rule also depends on α being exactly linear in cos θ: a quadrupole or other non-dipole pattern would generally break it.

```lean
/-- In this world, the inferred elementary charge varies across the sky, but the sum
of its squares over any pair of opposite directions is the same for every pair. -/
def Result (w : World) : Prop :=
  (∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧ w.charge n ≠ w.charge m) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: (1) two unit directions exist where the inferred charge differs, and (2) e(n)² + e(−n)² is the same for every antipodal pair. The "observer can test this" line is just the contrapositive of (2). The "Why the hypothesis is needed" section is commentary and doesn't add to the theorem. But "e² averaged over opposite points is the same in every direction" is only a restatement of (2), not a new result.
- **From the wild part: NO.** The result is a relabelled restatement of the hypothesis.
  - `charge` is defined as √(K·α(n)) with a constant K = 4πε₀ħc > 0, so e(n)² = K·α(n) by definition. Every statement about e² is a statement about α scaled by K.
  - Part (1) is just A ≠ 0 seen through a function that only ever increases (√(K·)). A dipole means α(d) ≠ α(−d), and nothing more is shown.
  - Part (2) is basic algebra: any function of the form α₀(1 + A·n·d) is a constant plus a term that flips sign under n → −n, so the antipodal sum is always 2α₀. That holds for any monopole-plus-dipole field. It has nothing to do with Webb's data, the fine-structure constant, or physics. The "sum rule" just says a dipole has no monopole part in its antisymmetric half.
  - Choosing to read the variation as a change in e, rather than in c or ħ, is a modelling convention. The model fixes c, ħ and ε₀ by hand, so the "e varies" conclusion is built into the definitions, not derived.
  - The physically interesting consequence in the hypothesis text, that the equivalence principle must fail, isn't formalised anywhere.
- **Novelty: KNOWN.** Treating a change in α as a change in e is standard (Bekenstein 1982; the Sandvik–Barrow–Magueijo model), and the literature notes that choosing between varying e, c or ħ is a convention, not physics. That a pure dipole cancels between antipodes is textbook spherical-harmonics parity (odd ℓ = 1). Spatial-dipole analyses of α already use the form α₀(1 + A cos θ). I found no paper that states this exact "antipodal e² sum rule," but only because it's too trivial to write down.
- **Verdict:** not worth keeping. It's a definitional rewrite plus the parity of ℓ = 1. The Lean proof is correct but says nothing new about the hypothesis.

Sources:
- [Bekenstein, gr-qc/0208081](https://www.arxiv.org/abs/gr-qc/0208081)
- [Martins, The status of varying constants (1709.02923)](https://arxiv.org/pdf/1709.02923)
- [Uzan, hep-ph/0205340](https://arxiv.org/pdf/hep-ph/0205340)
- [Spatial Variations of Fundamental Constants, astro-ph/9904116](https://arxiv.org/pdf/astro-ph/9904116)
- [Webb et al. 2010, 1008.3907](https://arxiv.org/abs/1008.3907)
