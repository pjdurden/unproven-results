# S² × S² has no metric with sectional curvature bounded below by a positive constant

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean](043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean)

## Result
Fix any constant κ > 0. No smooth Riemannian metric g on S² × S² satisfies

⟨R(u,v)v, u⟩ ≥ κ · (g(u,u) g(v,v) − g(u,v)²)

at every point and for every pair of linearly independent tangent vectors u, v. Equivalently, no metric on S² × S² has sectional curvature K ≥ κ > 0, which is the condition used in the Bonnet–Myers and sphere-theorem settings.

The curvature tensor here is the one the frozen statement uses: Levi-Civita Christoffel symbols in the chart at p, evaluated at the chart centre.

## How it follows from the hypothesis
1. Suppose g is a smooth metric and κ > 0 satisfies the curvature bound. At each point p, take the Christoffel symbols Γ that come with the bound. They are smooth on the chart target and satisfy the Koszul identity.
2. Strict Cauchy–Schwarz (`area_pos`): g p is symmetric and positive definite, so for linearly independent u, v the area term g(u,u)g(v,v) − g(u,v)² is strictly positive. The proof:
   - u ≠ 0, so a := g(u,u) > 0.
   - Put w := a·v − g(u,v)·u. Linear independence of (u, v) forces w ≠ 0, because its coefficient on v is a ≠ 0.
   - Expanding with symmetry gives g(w,w) = a·(g(u,u)g(v,v) − g(u,v)²).
   - Since g(w,w) > 0 and a > 0, the area term is positive.
3. So κ · area > 0. The bound then gives ⟨R(u,v)v, u⟩ > 0 for every linearly independent pair at every point. That is exactly positive sectional curvature in the frozen sense.
4. This contradicts the Hopf hypothesis, so no such pair (g, κ) exists.

## Why the hypothesis is needed
S² × S² is compact. On a compact manifold, positive sectional curvature everywhere is equivalent to K ≥ κ for some κ > 0, because the minimum of K over the compact Grassmann bundle of 2-planes is attained. So the Result is equivalent to the open Hopf conjecture.

Nothing in Mathlib rules out such a metric. The known obstructions (Bonnet–Myers, Synge, Gauss–Bonnet, the Euler characteristic) are all consistent with S² × S² carrying positive curvature. The only thing excluding the pinched metric here is the hypothesis itself.

```lean
/-- No smooth Riemannian metric on `S² × S²` has sectional curvature bounded below by a
positive constant `κ`: `⟨R(u,v)v,u⟩ ≥ κ (g(u,u) g(v,v) - g(u,v)²)` for all independent `u, v`. -/
def Result : Prop :=
  ¬ ∃ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (κ : ℝ), 0 < κ ∧ HopfIsSmoothMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
        κ * (g p u u * g p v v - g p u v ^ 2) ≤
          hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text states what `Result` says: no smooth metric on S²×S² has sectional curvature K ≥ κ > 0, with the curvature defined by the same chart-based Levi-Civita construction. One part of the formula is written differently. The area term uses the raw `g p`, while the curvature side uses `hopfCoordMetric g p` at the chart centre. At the centre the chart-transition derivative is the identity (y = chart p p, q = p), so the two agree and the statement is the honest pinched one. The "Why the hypothesis is needed" section adds that the Result is equivalent to Hopf by compactness. That is a side remark: it is true mathematically, but it is neither proved nor part of `Result`. It does not change what is claimed.
- **FROM_WILD = NO.** `Result` is a direct weakening of the hypothesis. If K ≥ κ > 0 then K > 0, because by Cauchy–Schwarz the area term is positive. So "no metric with K ≥ κ > 0" follows from "no metric with K > 0" by contraposition. The hypothesis is used only by plugging in the obvious instance. The only real content is the strict Cauchy–Schwarz lemma, which is routine linear algebra. The text itself admits that `Result` is equivalent to the open conjecture on a compact manifold, so this is the Hopf conjecture restated, not a consequence of it. Nothing new is learned, and it is not worth keeping.
- **NOVELTY = KNOWN.** On a compact manifold, K > 0 and K ≥ κ > 0 are the same condition. This is standard: the minimum of K over the compact Grassmann bundle of 2-planes is attained. The pinched form is just the textbook statement of the Hopf S²×S² conjecture. Wikipedia also notes that for pinched curvature, related Hopf-type statements follow from the sphere theorem.
- **Side note.** The search summary mentions a 2026 MathWorld report that Brendle and Hung announced a positive-curvature metric on S²×S². I could not verify it. If it holds up, it would refute the hypothesis, and with it this result. Check it before relying on anything that assumes Hopf.
- Search: "Hopf conjecture S2 x S2 positive sectional curvature compact equivalent pinched K ≥ κ > 0".

Sources:
- [Hopf conjecture – Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [Positive biorthogonal curvature on S²×S² (arXiv:1210.0043)](https://arxiv.org/pdf/1210.0043)
- [On a generalized conjecture of Hopf with symmetry (arXiv:1402.7255)](https://arxiv.org/pdf/1402.7255)
