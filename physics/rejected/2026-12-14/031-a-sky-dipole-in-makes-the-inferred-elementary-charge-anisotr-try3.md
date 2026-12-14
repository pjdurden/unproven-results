# A sky dipole in α makes the inferred elementary charge anisotropic in a way that is not a dipole and survives averaging over opposite directions

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-inferred-elementary-charge-anisotr-try3.lean](031-a-sky-dipole-in-makes-the-inferred-elementary-charge-anisotr-try3.lean)

## Result
Hold c, ħ and ε₀ fixed. Take a world where α varies across the sky as a true dipole, α(n) = α₀(1 + A n·d) with A ≠ 0. Infer the elementary charge in each direction from e(n) = √(4π ε₀ ħ c α(n)). Then two things hold:

1. **Opposite-direction averaging fails.** There are two directions n and m where the sum of the inferred charges from opposite points of the sky differs: e(n) + e(−n) ≠ e(m) + e(−m). For α, this antipodal sum is the same on every axis. For e, it depends on the axis.
2. **The charge cannot be fit by a dipole.** No constant e₀, coefficient B and vector d′ satisfy e(n) = e₀(1 + B n·d′) in every direction. This rules out a constant charge (B = 0), a pure dipole, and a dipole about any other axis.

In plain terms: if the Webb dipole in α is real and the other constants are fixed, the charge anisotropy it implies must include parts that are even under reversing direction (higher multipoles). A pure dipole fit cannot capture it, and averaging opposite skies does not remove it.

## How it follows from the hypothesis
1. **A second test direction.** For any unit axis d, one of the three coordinate unit vectors b has (b·d)² < 1. Not all three of d₀², d₁², d₂² can be at least 1, because they add up to 1.
2. **Squared charges.** On every unit direction, α > 0, so e(n)² = κ α(n) with κ = 4π ε₀ ħ c > 0.
3. **Sums along each axis.** The dipole formula gives κα(d) + κα(−d) = 2κα₀ = κα(b) + κα(−b). This uses d·d = 1, (−d)·d = −1 and (−b)·d = −(b·d).
4. **Assume the antipodal charge sums are equal.** Suppose e(d) + e(−d) = e(b) + e(−b). Squaring this and subtracting step 3 gives e(d)e(−d) = e(b)e(−b).
5. **Square again.** This gives κ²α(d)α(−d) = κ²α(b)α(−b). With the dipole formula, this becomes κ²α₀²(1 − A²) = κ²α₀²(1 − A²t²), where t = b·d.
6. **Contradiction.** So (κα₀)² · A² · (1 − t²) = 0. Each factor is nonzero: κ > 0, α₀ > 0, A ≠ 0 and t² < 1. So the two antipodal sums differ, which is part 1.
7. **No dipole fit.** If e(n) = e₀(1 + B n·d′) held, then e(n) + e(−n) = 2e₀ for every n, because (−n)·d′ = −(n·d′). That contradicts step 6, which proves part 2.

## Why the hypothesis is needed
Take a world where α is the same in every direction, as in standard physics. Then e(n) is constant. It equals e₀(1 + 0 · n·0), so it fits the dipole form, and every antipodal sum equals 2e₀. Both parts of Result fail.

Step 6 needs both A ≠ 0 and the exact dipole formula. Those two facts are what make κ²α(n)α(−n) = κ²α₀²(1 − A²(n·d)²) depend on the axis while α(n) + α(−n) does not.

```lean
/-- If α has a true sky dipole, with c, ħ, ε₀ fixed, the elementary charge
e(n) = √(4π ε₀ ħ c α(n)) cannot be made direction independent by averaging
opposite skies, and it is not of dipole form (constant, or a dipole about
any axis). -/
def Result (w : World) : Prop :=
  (∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧
      w.charge n + w.charge (-n) ≠ w.charge m + w.charge (-m)) ∧
  ¬ ∃ e0 B : ℝ, ∃ d' : Fin 3 → ℝ,
      ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n = e0 * (1 + B * dot n d')
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English describes Result accurately. Part 1, the unequal antipodal sums e(n)+e(−n) ≠ e(m)+e(−m), is stated correctly. So is part 2, that there are no e₀, B, d′ with e(n) = e₀(1 + B n·d′) on unit vectors. Since B = 0 and an arbitrary d′ are allowed, part 2 does rule out a constant and a dipole about any axis. One phrase goes slightly too far: "must include… higher multipoles." Result only says the profile is not exactly of the form constant plus dipole, which is what "higher multipoles" means in the plain-terms gloss. Nothing more is claimed.

**From wild: no.** Once Hypothesis is assumed, Result is a fact about square roots, not physics. If f(n) = α₀(1 + A n·d) with A ≠ 0, then √(κf) is not affine in n·d. The antipodal sum √(1+At) + √(1−At) is strictly decreasing in t², because the square root is strictly concave. The proof does exactly this, through squaring twice. The physics enters only through two choices:
- (a) e is defined as √(4πε₀ħcα) with c, ħ and ε₀ held fixed. That is a modelling convention, and a dubious one, since only the dimensionless α is observable. "Varying e with c, ħ, ε₀ fixed" has no operational meaning beyond "α varies." The Lean `charge` field is just a renamed √α.
- (b) α is assumed to be an exact dipole. This is the hypothesis used once and then fed into a nonlinear map.

The theorem would hold equally for "temperature has a dipole, so √temperature is not a dipole." None of the content comes from constants varying across space. Physically the result is also empty. Webb et al. report A ~ 10⁻⁵, so the even-parity part of e(n) is about A²/8 ~ 10⁻¹¹. That is far below any measurement and is an artifact of the chosen parametrisation: fit e² or ln e and the anisotropy is a pure dipole again. A hostile referee would call this a change-of-variables effect, not a prediction. The "averaging opposite skies fails" headline sounds like a statement about observational systematics, but it is only Jensen's inequality.

**Novelty: known.** The underlying mathematics is elementary: a Taylor expansion √(1+x) = 1 + x/2 − x²/8 + …, which brings in a quadrupole term. I searched for the Webb/King α-dipole together with variation of e, √α and quadrupole terms. The search found only the original dipole papers ([Webb et al. 2010](https://ar5iv.labs.arxiv.org/html/1008.3907), [King et al. 2012](https://arxiv.org/pdf/1202.4758), [Berengut et al.](https://arxiv.org/pdf/1009.0591)) and nothing on this particular remark. It is unpublished because it is trivial, not because it is new. Also note that the evidence for the hypothesis is contested and has not been independently confirmed. Verdict: do not keep.

Sources:
- https://ar5iv.labs.arxiv.org/html/1008.3907
- https://arxiv.org/pdf/1202.4758
- https://ar5iv.labs.arxiv.org/html/1202.4758
- https://arxiv.org/pdf/1009.0591
- https://arxiv.org/pdf/2203.06142
