# No negative-definite metric on S² × S² has curvature numerator negative on every plane

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [043-no-negative-definite-metric-on-s-s-has-curvature-numerator-n-try2.lean](043-no-negative-definite-metric-on-s-s-has-curvature-numerator-n-try2.lean)

## Result

Let `h` be a smooth field of symmetric bilinear forms on S² × S² that is negative definite at every point. A Riemannian metric has signature (4,0); this field has signature (0,4). Build its Levi-Civita connection and its curvature with the same Koszul formula and the same curvature expression that the hypothesis uses. Then `h` cannot have ⟨R(u,v)v, u⟩_h < 0 for every pair of linearly independent tangent vectors u, v.

## How it follows from the hypothesis

1. Assume a smooth negative-definite `h` exists with ⟨R(u,v)v,u⟩_h < 0 on every independent pair, at the centre of every chart.
2. Set g = −h. Then g is symmetric and positive definite.
3. In every chart, the coordinate expression of g is the negative of the coordinate expression of h. Lemma `coord_neg_apply` proves this pointwise, and lemmas `coord_neg` and `coord_neg_fun` prove it as an equality of functions. So g is smooth in every chart.
4. The derivative of the coordinate metric also changes sign. Lemma `fderiv_coord_neg_apply` gets this from `fderiv_neg` and evaluates it on vectors. The Koszul equation is linear in the metric, so the Christoffel field Γ of h also satisfies the Koszul equation for g. Γ itself does not change, so it is still smooth.
5. The curvature `hopfCoordCurv Γ` depends only on Γ, so it does not change either. The curvature numerator for g is the negative of the numerator for h, so it is strictly positive on every independent pair.
6. So g would be a smooth Riemannian metric on S² × S² with positive sectional curvature. The hypothesis rules this out.

## Why the hypothesis is needed

The sign flip g = −h makes the Result equivalent to the hypothesis, and `reverse` proves the converse. Proving the Result without the hypothesis would mean showing that every smooth Riemannian metric on S² × S² has a plane where the curvature numerator is ≤ 0. That is the open Hopf problem itself, and no weaker known fact about the curvature of S² × S² gives the Result. The Result is the hypothesis carried over to the opposite signature, so it is close to a restatement.

```lean
/-- `h` is a smooth negative-definite symmetric bilinear field on `S² × S²`
(a signature (0,4) metric), smooth in every chart. -/
def HopfIsSmoothNegMetric (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  (∀ x u, u ≠ 0 → h x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The curvature numerator `⟨R(u,v)v,u⟩_h` of `h` is strictly negative on every
independent pair, at the centre of every chart, with Levi-Civita Christoffel symbols. -/
def HopfNegSectional (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric h p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

/-- No smooth negative-definite metric on `S² × S²` has everywhere negative
curvature numerator. -/
def Result : Prop :=
  ¬ ∃ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric h ∧ HopfNegSectional h
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:33:6: error: `simp` made no progress

