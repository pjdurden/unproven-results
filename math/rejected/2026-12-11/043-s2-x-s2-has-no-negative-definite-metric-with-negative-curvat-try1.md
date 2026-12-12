# S2 x S2 has no negative-definite metric with negative curvature form

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [043-s2-x-s2-has-no-negative-definite-metric-with-negative-curvat-try1.lean](043-s2-x-s2-has-no-negative-definite-metric-with-negative-curvat-try1.lean)

## Result
Take a smooth field of symmetric, negative-definite bilinear forms on the tangent spaces of S² × S². Call it a "negative metric". The Christoffel symbols (Koszul formula) and the Riemann tensor are defined exactly as for an ordinary metric. The result says no negative metric has curvature form ⟨R(u,v)v, u⟩ that is strictly negative for every linearly independent pair u, v at every point.

This result is not surprising: it is equivalent to the hypothesis, and the converse is proved below by the same sign flip. Its content is that the Koszul and curvature definitions behave correctly when the metric is negated.

## How it follows from the hypothesis
1. Suppose g is a negative metric with negative curvature form. Look at the field -g.
2. (`coord_neg`) In every chart, the coordinate expression of -g is the negative of the coordinate expression of g. This holds because `bilinearComp` is linear in the form.
3. So -g is symmetric and positive definite. Its coordinate expressions are smooth, because they are negatives of smooth maps. That makes -g a smooth Riemannian metric.
4. (`fderiv_neg_apply'`, `chr_neg`) The derivative of -G is minus the derivative of G. The Koszul identity is linear in G. So any Γ that is a Christoffel field for G is also one for -G: the Levi-Civita symbols are unchanged by g ↦ -g.
5. The curvature R depends only on Γ, so it is unchanged. The form ⟨R(u,v)v, u⟩ computed with -g is the negative of the one computed with g. That makes it strictly positive.
6. So -g is a smooth metric of positive sectional curvature on S² × S², which the hypothesis rules out.

## Why the hypothesis is needed
The converse is also proved by the same argument: the Hopf statement follows from the Result. So proving the Result outright would settle the open Hopf conjecture for S² × S².

```lean
open Metric

/-- A smooth negative-definite symmetric field of bilinear forms on `S² × S²`. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The curvature form `⟨R(u,v)v,u⟩_g` of `g` is strictly negative everywhere. -/
def HopfNegativeCurvForm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧ HopfNegativeCurvForm g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the Lean `Result`. Both describe a smooth, symmetric, negative-definite field g on S²×S², with Christoffel symbols from the Koszul identity and the curvature form ⟨R(u,v)v,u⟩_g required to be < 0 for every linearly independent pair at every point. Result says no such g exists. The English says no more than that, and it openly calls the statement equivalent to the hypothesis.
- **FROM_WILD: NO.** Result is the Hopf conjecture with a sign flip, nothing more. Replacing g with −g leaves the Koszul identity unchanged (it is linear in G), so Γ and R stay the same while the curvature form changes sign. That makes the negative-definite version and the original definitionally interchangeable. The submission says the converse is proved the same way, so Result is just a restatement. The hypothesis is used, but only through this algebra (bilinearComp and fderiv are linear in the form). Nothing new about positive curvature or product structure comes out of it. All this shows is that the formalized Koszul and curvature definitions behave correctly when the metric is negated, which is standard semi-Riemannian geometry: scaling the metric by a constant, including −1, leaves the Levi-Civita connection unchanged.
- **NOVELTY: KNOWN.** The statement is the Hopf conjecture for S²×S², which is well documented. That g ↦ −g preserves the connection and flips the sign of the curvature form is textbook material. My search found no paper stating this "negative metric" version separately, and none would be expected because it is trivial.
- **Caveat on the hypothesis itself.** One search result said MathWorld reports a 2026 announcement by Brendle and Hung of a positive-curvature metric on S²×S². I did not check this against the original preprint or any other source. If it holds, the hypothesis is false and Result is false too. My verdict doesn't depend on it either way.
- **Verdict:** Don't keep it. It is a definitional sign-flip restatement with no new content.

Sources:
- [Hopf conjecture (Wikipedia)](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [MathWorld: Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html)
- [Positive biorthogonal curvature on S²×S² (arXiv 1210.0043)](https://arxiv.org/pdf/1210.0043)
- [On a generalized conjecture of Hopf with symmetry (arXiv 1402.7255)](https://arxiv.org/pdf/1402.7255)
