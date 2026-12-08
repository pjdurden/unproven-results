# S² × S² carries no negative-definite metric with negative sectional curvature

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [043-s-s-carries-no-negative-definite-metric-with-negative-sectio-try1.lean](043-s-s-carries-no-negative-definite-metric-with-negative-sectio-try1.lean)

## Result

Take any smooth field `g` of symmetric, negative-definite bilinear forms on S² × S². For independent tangent vectors u, v, the sectional curvature of the plane they span is

K(u,v) = ⟨R(u,v)v, u⟩ / (g(u,u) g(v,v) − g(u,v)²).

Curvature is computed in Mathlib's charts. It uses Levi-Civita Christoffel symbols of `g`, which are given by the Koszul formula. The Result says that for every such `g`, some point has a plane where K is not strictly negative. In other words, S² × S² has no smooth negative-definite metric whose sectional curvature is negative everywhere.

## How it follows from the hypothesis

1. Suppose `g` is a smooth negative-definite metric whose sectional curvature is negative everywhere. Set `g' := -g`. Then `g'` is symmetric and positive definite. Its coordinate form is minus the coordinate form of `g` (`coord_neg`). So `g'` is smooth in every chart (`ContDiffOn.neg`).
2. The Koszul formula is linear in the metric. The derivative of `-G` is minus the derivative of `G` (`fd_neg_apply`, from `fderiv_neg`). So any Christoffel field `Γ` for `G` is also a Christoffel field for `-G` (`christ_neg`). Hence `g` and `g'` have the same curvature tensor `R`.
3. At a chart center, the coordinate form is symmetric (`coord_symm`) and negative semidefinite (`coord_nonpos`).
4. A discriminant argument gives a Cauchy–Schwarz inequality for semidefinite forms (`cs_nonpos`). So the Gram denominator D satisfies D ≥ 0.
5. We have K = N/D < 0 and D ≥ 0. If N were at least 0, then N/D would be at least 0. So the numerator N is negative.
6. With `g'`, ⟨R(u,v)v,u⟩ equals −N > 0 for every independent pair at every chart center. So `g'` is a smooth metric of positive sectional curvature on S² × S². This contradicts the Hypothesis.

## Why the hypothesis is needed

The sign flip also works in the other direction. Suppose `g` is a Riemannian metric with positive curvature. Then `-g` is negative definite and has the same Christoffel symbols. Its curvature numerator is negative. Its Gram denominator is positive by strict Cauchy–Schwarz. So its normalized sectional curvature is negative everywhere.

This makes the Result equivalent to the Hopf conjecture for S² × S², which is open. The converse is argued here but not formalized below. Any proof of the Result that did not use the Hypothesis would settle the conjecture.

```lean
/-- `g` is a smooth field of symmetric negative-definite forms on `S² × S²`. -/
def HopfIsNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- Normalized sectional curvature `⟨R(u,v)v,u⟩ / (G(u,u)G(v,v) - G(u,v)^2)`. -/
def hopfSecCurv (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV) : ℝ :=
  G y (hopfCoordCurv Γ y u v v) u / (G y u u * G y v v - G y u v ^ 2)

/-- Strictly negative normalized sectional curvature at every point. -/
def HopfNegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfSecCurv (hopfCoordMetric g p) Γ (extChartAt HopfI p p) u v < 0

/-- `S² × S²` has no smooth negative-definite metric of negative sectional curvature. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsNegMetric g ∧ HopfNegSectional g
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:18:33: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Neg (HopfV →L[ℝ] HopfV →L[ℝ] HopfV →L[ℝ] ℝ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Proof.lean:18:50: error: unsolved goals
G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ
y : HopfV
⊢ sorry ()
Proof.lean:24:12: warning: This simp argument is unused:
  fderiv_neg

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Proof.lean:26:6: warning: declaration uses `sorry`
Proof.lean:29:2: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
Proof.lean:28:2: warning: Unused tactic linter: `rw [fd_neg_eq G y]` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:29:2: warning: Unused tactic linter: `first
| rfl
| simp` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:68:36: warning: `ContinuousLinearMap.add_apply` has been deprecated: Use `add_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.add_apply` to `add_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵a̵d̵d̵_̵a̵p̵p̵l̵y̵a̲d̲d̲_̲a̲p̲p̲l̲y̲
Proof.lean:69:8: warning: `ContinuousLinearMap.smul_apply` has been deprecated: Use `smul_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.smul_apply` to `smul_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵s̵m̵u̵l̵_̵a̵p̵p̵l̵y̵s̲m̲u̲l̲_̲a̲p̲p̲l̲y̲
Proof.lean:90:17: warning: `ContinuousLinearMap.neg_apply` has been deprecated: Use `neg_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.neg_apply` to `neg_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵n̵e̵g̵_̵a̵p̵p̵l̵y̵n̲e̲g̲_̲a̲p̲p̲l̲y̲
Proof.lean:94:17: warning: `ContinuousLinearMap.neg_apply` has been deprecated: Use `neg_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.neg_apply` to `neg_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵n̵e̵g̵_̵a̵p̵p̵l̵y̵n̲e̲g̲_̲a̲p̲p̲l̲y̲
Proof.lean:125:17: warning: `ContinuousLinearMap.neg_apply` has been deprecated: Use `neg_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.neg_apply` to `neg_apply x`).

Hint: Replace the deprecated name:
  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵L̵i̵n̵e̵a̵r̵M̵a̵p̵.̵n̵e̵g̵_̵a̵p̵p̵l̵y̵n̲e̲g̲_̲a̲p̲p̲l̲y̲

