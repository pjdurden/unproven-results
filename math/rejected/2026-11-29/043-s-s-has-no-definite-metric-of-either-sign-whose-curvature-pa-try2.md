# S² × S² has no definite metric of either sign whose curvature pairing has the sign of the metric, after any constant rescaling

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [043-s-s-has-no-definite-metric-of-either-sign-whose-curvature-pa-try2.lean](043-s-s-has-no-definite-metric-of-either-sign-whose-curvature-pa-try2.lean)

## Result
Let h be a smooth field of symmetric bilinear forms on S² × S². Let s be a nonzero real constant such that s·h is positive definite. Then h cannot be "s-signed curved", which means both of the following hold:
- In every chart, h has smooth Levi-Civita Christoffel symbols Γ, given by the Koszul formula for h.
- At the chart center, s · h(R(u,v)v, u) > 0 for every linearly independent pair u, v.

With s = -1 this says: no smooth negative-definite form on S² × S² has h(R(u,v)v,u) < 0 for all independent pairs. The same argument rules out every other nonzero scale, positive or negative.

## How it follows from the hypothesis
1. Set g = s·h. In every chart, the coordinate expression of g is s times the coordinate expression of h (`coord_smul`). So g is symmetric and smooth in every chart. It is positive definite because s·h(x)(u,u) > 0.
2. For s ≠ 0, the derivative of y ↦ s·G(y) is s times the derivative of G. This holds with no differentiability assumption (`fderiv_smul_gen`, specialised in `fderiv_smul_ne`). If G is not differentiable at a point, then s·G is not differentiable there either, because G = s⁻¹·(s·G). In that case both derivatives are zero.
3. The Koszul formula has degree one in the metric. So any Christoffel symbols Γ for h are also Christoffel symbols for s·h (`chr_smul`). It follows that h and g give the same curvature tensor R.
4. The curvature pairing of g is g(R(u,v)v,u) = s·h(R(u,v)v,u), which is positive by assumption. So g would be a smooth Riemannian metric of positive sectional curvature on S² × S². This contradicts the Hypothesis.

## Why the hypothesis is needed
With s = 1, Result is exactly the statement that S² × S² has no positively curved Riemannian metric. So proving Result outright would settle the Hopf conjecture for S² × S², which is open. With s = -1, both the metric and the curvature sign are flipped. Every other nonzero scale is another case of the same kind.

```lean
/-- `h` is a smooth field of symmetric bilinear forms on `S² × S²`. -/
def SmoothSymForm (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The Levi-Civita curvature pairing of `h` has sign `s` on every independent pair. -/
def CurvPairingSign (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (s : ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < s * hopfCoordMetric h p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

def Result : Prop :=
  ∀ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, SmoothSymForm h →
    ∀ s : ℝ, s ≠ 0 → (∀ x u, u ≠ 0 → 0 < s * h x u u) → ¬ CurvPairingSign h s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **This is not worth keeping.** Result says the same thing as Hypothesis, with a scalar factor added that does nothing.

- **Match:** The English matches Result. The quantifiers are the same: h is a smooth symmetric form, s ≠ 0, and s·h is positive definite. The curvature condition is the same too: smooth Christoffel symbols exist and satisfy the Koszul formula for h, and s·h(R(u,v)v,u) > 0. The title's phrase "either sign … after any constant rescaling" says the same thing.
- **From the wild part:**
  - Setting s = 1 in Result gives exactly Hypothesis, so Result implies Hypothesis.
  - The other direction is the four-step reduction in the writeup: put g = s·h, and the Koszul formula and the curvature R stay the same under constant rescaling. That is basic textbook geometry: the Levi-Civita connection does not change when the metric is multiplied by a constant, so neither does R, and the sign of the sectional-curvature pairing follows the scale factor.
  - So Result and Hypothesis are equivalent. Hypothesis is used whole, through one instance g = s·h. Nothing new is derived from the wild part. The case s < 0 just relabels a negative-definite h as the positive-definite metric −h. It is a disguised restatement, so the answer is NO.
- **Novelty:** That curvature scales with the metric and the connection does not change is standard and well known. The statement itself is the Hopf conjecture for S²×S² with s carried along. One search on the Hopf conjecture, S²×S² and scaling found no separate treatment of this variant, because it has no content of its own.
- **Side note on the hypothesis itself:** MathWorld lists an announcement by Brendle and Hung (2026) of a metric with positive sectional curvature on S²×S². If that holds, Hypothesis is false, and this conditional result is empty as well as trivial. I have not confirmed the announcement independently.

Sources:
- [Hopf conjecture – Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [On a generalized conjecture of Hopf with symmetry (Amann–Kennard)](https://arxiv.org/pdf/1402.7255)
- [Positive biorthogonal curvature on S²×S²](https://arxiv.org/pdf/1210.0043)
- [Journal of Mathematics 2022 (conformal / doubly warped metrics on S²×S²)](https://doaj.org/article/20a0f2cb2d804c5b83010575cb34eaaa)
