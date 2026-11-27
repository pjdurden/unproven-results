# An exact dipole in α means the elementary charge cannot be a dipole

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [031-an-exact-dipole-in-means-the-elementary-charge-cannot-be-a-d-try3.lean](031-an-exact-dipole-in-means-the-elementary-charge-cannot-be-a-d-try3.lean)

## Result
Suppose the line-of-sight fine-structure constant is an exact dipole on the sky. Then the elementary charge implied in each direction, e(n) = √(4π ε₀ ħ c α(n)), cannot be written as any monopole plus dipole, e(n) = e₀ + B (n·q). This holds for every choice of e₀, B and vector q.

So a survey that fits a pure dipole to the inferred charge, rather than to α, must find a leftover anisotropy. It has even parity: the antipodal sum e(n) + e(−n) is smallest along the α-axis and strictly larger in some other direction. With constant α the charge is a monopole, and the Result fails.

## How it follows from the hypothesis
1. **Antipodes.** If n is a unit vector, so is −n, and (−n)·d = −(n·d).
2. **An off-axis direction exists.** Because d is a unit vector, at least one coordinate has d_i² < 1. The matching basis vector u is a unit vector with t := u·d and t² < 1.
3. **α along the four directions.** Write K = 4π ε₀ ħ c > 0. The hypothesis gives α(±d) = α₀(1 ± A) and α(±u) = α₀(1 ± A t).
4. **Equal sums, unequal products.** The two pairs have the same sum: Kα(d) + Kα(−d) = Kα(u) + Kα(−u) = 2Kα₀. Their products differ: (Kα₀)²(1 − A²) < (Kα₀)²(1 − A²t²). This is where A ≠ 0 is needed: the gap is exactly (Kα₀)² A² (1 − t²) > 0.
5. **Square-root comparison.** For nonnegative numbers with a + b = c + e and ab < ce, we get √a + √b < √c + √e. To see this, square both sides and use √a √b = √(ab) < √(ce). So e(d) + e(−d) < e(u) + e(−u).
6. **No monopole-plus-dipole fit.** If e(n) = e₀ + B (n·q) held on all unit vectors, step 1 would give e(n) + e(−n) = 2e₀ for every direction. That contradicts step 5.

## Why the hypothesis is needed
Take a world with constant α = 1/137. Then e(n) is the same constant in every direction, so it is a monopole: e₀ = that constant, B = 0, q = 0. The Result fails there (`needs`).

The argument uses the actual dipole in α in two places. The nonzero amplitude A creates the strict gap in step 4. The positivity of α in both directions along the axis is what lets you take real square roots of all four values. The fact that drives the Result is that the square root is strictly concave: a dipole in α² ∝ e² cannot also be a dipole in e.

```lean
/-- The implied elementary charge is an exact monopole plus dipole on the sky. -/
def ChargeIsDipole (w : World) : Prop :=
  ∃ e0 B : ℝ, ∃ q : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n →
    w.charge n = e0 + B * dot n q

/-- No monopole-plus-dipole profile reproduces the implied elementary charge. -/
def Result (w : World) : Prop := ¬ ChargeIsDipole w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says that no monopole-plus-dipole profile reproduces `w.charge`. The English goes further. It claims the antipodal sum e(n)+e(−n) "is smallest along the α-axis", but the proof only compares d against one off-axis basis vector u, and "smallest" (a global minimum) is not stated in `Result`. It also claims a survey "must find a leftover anisotropy", which is a claim about data analysis that the formal statement doesn't contain. Those are additions, so NO.
- **FROM_WILD.** The real content is that √(a + b·x) is not affine in x when b ≠ 0, which is just the strict concavity of the square root. The hypothesis does nothing except supply a nonconstant affine function of n·d. Any nonconstant affine profile for α would give the same result. So would any nonlinear map from α to a derived quantity, such as e ∝ √α or α². That is basic math, not physics from the wild claim.
- **The setup creates the result.** The theorem depends on the hypothesis being an *exact* dipole, which is a modelling choice and not what Webb et al. claim. With A ~ 10⁻⁵, e(n) = e₀(1 + ½A cosθ) + O(A²). So the "leftover anisotropy" is a quadrupole of size ~10⁻¹⁰, far below any measurement. Physically, fitting a dipole to e is the same as fitting one to α at this order.
- **The "implied charge" is a convention.** It assumes ε₀, ħ and c are fixed while α varies. Since the 2019 SI redefinition, e is exact and ε₀ is the measured quantity, so "e varies" is a choice of units, not something you could observe.
- **Novelty.** Δe/e = ½Δα/α (since α ∝ e²) is textbook. That √ of a dipole is a dipole plus higher multipoles is the ordinary Legendre expansion. I found nothing presenting this as a result, because it is trivial.
- **Verdict:** discard. It's a restated special case of the square root's nonlinearity, with no observable consequence and a claim that goes beyond what Lean checked.

Searches: one query on the Webb/King α dipole, the Δα/α definition, and how it relates to variation in e.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- [ar5iv 1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [Planck intermediate results XXIV, arXiv:1406.7482](https://arxiv.org/pdf/1406.7482)
- [A&A 10.1051/0004-6361/201219286](https://www.aanda.org/10.1051/0004-6361/201219286)
- [arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
