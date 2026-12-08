# S² × S² has no definite metric, of either sign, whose curvature form has the same sign as the metric

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [043-s-s-has-no-definite-metric-of-either-sign-whose-curvature-fo-try2.lean](043-s-s-has-no-definite-metric-of-either-sign-whose-curvature-fo-try2.lean)

## Result
Let g be a smooth field of symmetric bilinear forms on S² × S², definite with a fixed sign ε = ±1, meaning ε·g(u,u) > 0 for every nonzero tangent vector u. Then it cannot happen that ε·⟨R(u,v)v, u⟩_g > 0 for every linearly independent pair at every point. In the case ε = −1, this says S² × S² has no smooth negative-definite metric whose curvature form ⟨R(u,v)v,u⟩ is negative everywhere. Reversing the sign of the metric does not get around the obstruction.

## How it follows from the hypothesis
1. Split on ε. If ε = 1, the data is a Riemannian metric with ⟨R(u,v)v,u⟩ > 0 everywhere. The hypothesis rules this out.
2. If ε = −1, set g' = −g. Then g' is symmetric and positive definite.
3. In each chart, the coordinate metric of g' is the negative of the coordinate metric of g (`coord_neg`). So g' is smooth in every chart.
4. The derivative of the negated chart metric is the negative of the original derivative (`fderiv_neg_apply3`). Negation is a continuous linear equivalence, and composing with one commutes with `fderiv` without needing differentiability.
5. Both sides of the Koszul identity change sign. So the same Γ gives the Christoffel symbols of g', and g' has the same curvature tensor R.
6. ⟨R(u,v)v,u⟩ computed with g' equals −⟨R(u,v)v,u⟩ computed with g, and that is positive by assumption. So g' is a positively curved Riemannian metric on S² × S², which the hypothesis forbids.
7. Converse: a positively curved Riemannian metric is exactly the case ε = 1, so Result and Hypothesis are equivalent.

## Why the hypothesis is needed
The map g ↦ −g turns the case ε = −1 into a positively curved Riemannian metric on S² × S². Ruling out that case is therefore exactly the open Hopf problem. The `reverse` theorem recovers the full Hypothesis from Result.

```lean
/-- `g` is a smooth field of symmetric forms on `S² × S²` that is definite of sign `ε = ±1`. -/
def HopfIsDefiniteMetric (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → 0 < ε * g x u u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The curvature form `⟨R(u,v)v,u⟩` has the sign `ε` on every independent pair, everywhere. -/
def HopfSignedSectional (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < ε * hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- No definite metric (positive or negative) on `S² × S²` has curvature of its own sign. -/
def Result : Prop :=
  ¬ ∃ (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ),
    HopfIsDefiniteMetric ε g ∧ HopfSignedSectional ε g
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:25:11: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  fderiv ?m.114 (⇑?iso ∘ ?f) ?x
in the target expression
  (((fderiv ℝ (⇑e ∘ G) y) u) w) z = -(((fderiv ℝ G y) u) w) z

G : HopfV → HopfBil
y u w z : HopfV
e : HopfBil ≃L[ℝ] HopfBil
he : ∀ (b : HopfBil), e b = -b
h : (fun y => -G y) = ⇑e ∘ G
⊢ (((fderiv ℝ (⇑e ∘ G) y) u) w) z = -(((fderiv ℝ G y) u) w) z
Proof.lean:63:38: warning: `ContinuousLinearMap.neg_apply` has been deprecated: Use `neg_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.neg_apply` to `neg_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵n̵e̵g̵_̵a̵p̵p̵l̵y̵n̲e̲g̲_̲a̲p̲p̲l̲y̲
Proof.lean:69:19: warning: `ContinuousLinearMap.neg_apply` has been deprecated: Use `neg_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.neg_apply` to `neg_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵n̵e̵g̵_̵a̵p̵p̵l̵y̵n̲e̲g̲_̲a̲p̲p̲l̲y̲

