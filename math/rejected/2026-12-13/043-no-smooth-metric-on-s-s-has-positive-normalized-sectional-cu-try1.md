# No smooth metric on S² × S² has positive normalized sectional curvature

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [043-no-smooth-metric-on-s-s-has-positive-normalized-sectional-cu-try1.lean](043-no-smooth-metric-on-s-s-has-positive-normalized-sectional-cu-try1.lean)

## Result
Sectional curvature is usually defined as a quotient. For a metric g and two tangent vectors u, v at a point, the numerator is ⟨R(u,v)v, u⟩. The denominator is the Gram determinant g(u,u)g(v,v) − g(u,v)². The frozen statement only asks about the numerator. The Result is about the quotient itself, which is the usual geometric quantity.

The Result: take any smooth Riemannian metric on S² × S². Then there is a point p with the following property. For every smooth Levi-Civita Christoffel field Γ in the chart at p, some pair of linearly independent vectors u, v has quotient K(u,v) ≤ 0. In other words, S² × S² has no metric whose true sectional curvature is positive everywhere.

## How it follows from the hypothesis
1. **The coordinate metric is never negative on a vector with itself.** In the chart at p, the coordinate metric at y is `B(u,w) = g_q(Tu, Tw)`, where T is the derivative of the chart transition. So `B(u,u) = g_q(Tu,Tu)`. If Tu = 0 this is 0. Otherwise it is positive, because g is positive definite (`coord_nonneg`).
2. **B is symmetric**, because g is symmetric (`coord_symm`).
3. **The Gram determinant is never negative** (`gram_nonneg`). For every real t, B(u + tv, u + tv) ≥ 0. Expanding, B(v,v)t² + 2B(u,v)t + B(u,u) ≥ 0 for all t. A quadratic that is never negative has discriminant ≤ 0 (Mathlib's `discrim_le_zero`). This gives B(u,u)B(v,v) − B(u,v)² ≥ 0.
4. **Proof by contradiction.** Suppose the Result fails. Then some smooth metric g has, at every p, a smooth Christoffel field Γ for which K(u,v) > 0 for every independent pair u, v.
5. **Turning K > 0 into numerator > 0.** Fix an independent pair. By step 3 the denominator is ≥ 0. If it were 0, then K = 0, since division by 0 gives 0 in Lean, which contradicts K > 0. So the denominator is positive. A positive quotient with a positive denominator has a positive numerator: ⟨R(u,v)v, u⟩ > 0.
6. **Contradiction with the hypothesis.** Step 5 holds for every p and every independent pair, using the same Γ. So g has positive sectional curvature in the sense of `HopfPositiveSectional`. Together with smoothness, this contradicts Hypothesis.

## Why the hypothesis is needed
The Result says that every smooth metric on S² × S² has a 2-plane of nonpositive normalized curvature somewhere. If a metric with positive sectional curvature existed, its quotient would be positive at every point. The reason is that its numerator is positive and its Gram determinant is positive on independent vectors (strict Cauchy–Schwarz). So the Result would fail. Proving the Result is therefore as hard as the Hopf problem for S² × S², which is open. The proof only uses Hypothesis through step 6. Steps 1 to 5 are elementary algebra that brings the normalized curvature down to the numerator form used in the frozen statement.

```lean
open Metric

/-- The Gram determinant `B(u,u) B(v,v) - B(u,v)^2` of two vectors for a bilinear form `B`. -/
def hopfGram (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  B u u * B v v - B u v * B u v

/-- The normalized sectional curvature `⟨R(u,v)v,u⟩ / (|u|^2 |v|^2 - ⟨u,v⟩^2)` at `p`,
computed in the chart at `p` with Christoffel field `Γ`. -/
def hopfSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p)
      (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u /
    hopfGram (hopfCoordMetric g p (extChartAt HopfI p p)) u v

/-- Every smooth Riemannian metric on `S² × S²` has a point where, for every smooth
Levi-Civita Christoffel field, some 2-plane has nonpositive normalized sectional curvature. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∃ p : HopfM, ∀ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target →
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target →
      ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧ hopfSectional g p Γ u v ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: don't keep it.** The Result is just the Hypothesis restated, and the Hypothesis now appears to be false.

**1. MATCH.** The English describes Result accurately. For every smooth metric g there is a point p such that, for every smooth Levi-Civita Christoffel field Γ in the chart at p, some independent pair u, v has normalized curvature K ≤ 0. "S² × S² has no everywhere-positive sectional curvature" is a fair summary. Its claim that the problem "is open" is out of date (see below), but that is about the problem's status, not about what Result says.

**2. FROM_WILD.** NO, because Result is a restatement of the Hypothesis. The only difference is the denominator: Result divides ⟨R(u,v)v,u⟩ by the Gram determinant, and that determinant is positive on independent vectors. So "K > 0" and "numerator > 0" mean the same thing, and Result is the Hopf statement for S² × S² with K in place of its numerator. The write-up admits this: steps 1–5 are basic algebra (Cauchy–Schwarz, plus Lean's x/0 = 0 convention), and the Hypothesis is used once, in step 6, as a direct contradiction. The two statements are logically equivalent, give or take a ∀/∃ swap over Γ. Nothing new is derived; the formal work just switches between the quotient and numerator definitions of sectional curvature.

**3. NOVELTY.** KNOWN. This is the Hopf conjecture for S² × S² itself. More seriously, it now looks false:
- Brendle and Hung, "A metric on S² × S² with positive sectional curvature", arXiv:2608.19068 (Aug 2026), constructs such a metric. They start from the product metric, apply a Cheeger deformation to get nonnegative curvature, then a third-order perturbation that makes curvature positive.
- Three December 2026 follow-ups build on it:
  - arXiv:2612.15031 gives a second-variation proof and an explicit metric.
  - arXiv:2612.00394 shows every C^∞ neighbourhood of the round product contains a positively curved metric.
  - arXiv:2612.08424 constructs one where the first projection is a Riemannian submersion.
- MathWorld's Hopf conjecture entry also mentions the Brendle–Hung construction.

I read the arXiv abstracts and summaries, not the full papers or any journal version. If the construction holds, the Hypothesis is false. Assuming this Lean encoding captures standard positive sectional curvature (the sign convention looks right), Result is then a false statement. Lean only shows that it follows from a premise that has itself been refuted.

Sources:
- [Hopf conjecture – Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [arXiv:2608.19068 – Brendle–Hung, A metric on S²×S² with positive sectional curvature](https://arxiv.org/abs/2608.19068)
- [arXiv:2612.15031 – Positively curved metrics on S²×S² via 2nd variation](https://arxiv.org/abs/2612.15031)
- [arXiv:2612.00394 – Rigidity and positive curvature near product metrics on S²×S²](https://arxiv.org/pdf/2612.00394)
- [arXiv:2612.08424 – Positive sectional curvature on S²×S² with a prescribed submersion](https://arxiv.org/html/2612.08424)
