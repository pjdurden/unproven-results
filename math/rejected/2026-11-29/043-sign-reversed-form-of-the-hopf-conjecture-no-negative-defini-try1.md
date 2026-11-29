# Sign-reversed form of the Hopf conjecture: no negative-definite metric on S² × S² with negative curvature pairing

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [043-sign-reversed-form-of-the-hopf-conjecture-no-negative-defini-try1.lean](043-sign-reversed-form-of-the-hopf-conjecture-no-negative-defini-try1.lean)

## Result
Let h be a smooth field of symmetric, negative-definite bilinear forms on S² × S², smooth in every chart. Build its Levi-Civita data the usual way: Christoffel symbols Γ from the Koszul formula for h, and curvature R from Γ. Then h cannot satisfy h(R(u,v)v, u) < 0 at every point for every pair of linearly independent tangent vectors u, v.

The Lean file also proves the converse. So Result is equivalent to the Hopf conjecture for S² × S².

## How it follows from the hypothesis
1. **Lemma `coordMetric_neg`.** Writing the field in a chart commutes with negation. The coordinate form of −h at p is the negative of the coordinate form of h at p, because the chart pullback T*(·)T is linear in the form.
2. **Lemma `fderiv_neg_apply`.** The derivative of y ↦ −G(y) is the negative of the derivative of G, whether or not G is differentiable. So every component of the derivative of −G is the negative of the matching component for G.
3. **Lemma `christoffel_neg`.** The Koszul formula is linear in the metric. So any Γ that solves the Koszul equations for G also solves them for −G. The Christoffel symbols of h and −h are the same, and so are their curvature tensors.
4. **Building a metric from h.** Suppose h is as in Result, and set g = −h.
   - g is symmetric.
   - g is positive definite, because h(u,u) < 0 for u ≠ 0.
   - g is smooth in every chart, by Step 1 and the fact that the negative of a smooth function is smooth.
5. **Curvature of g.** At each point, take the Γ given for h. It is still smooth, and by Step 3 it satisfies the Koszul equations for g. With the same R, g(R(u,v)v, u) = −h(R(u,v)v, u) > 0. So g is a smooth metric of positive sectional curvature on S² × S², which the hypothesis rules out.
6. **Converse.** If g is a smooth metric of positive sectional curvature, the same lemmas show that h = −g is a counterexample to Result.

## Why the hypothesis is needed
Lean proves Result ↔ Hypothesis (`main` and `reverse`). So a proof of Result without the hypothesis would prove the Hopf conjecture for S² × S², which is open. The argument adds one fact: flipping the sign of the metric leaves the Levi-Civita connection and the curvature tensor unchanged. That makes the conjecture equivalent to a statement about negative-definite forms with negative curvature pairing.

```lean
/-- `h` is a smooth negative-definite symmetric form field on `S² × S²`. -/
def NegDefSmoothForm (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  (∀ x u, u ≠ 0 → h x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The Levi-Civita curvature of `h` satisfies `h(R(u,v)v,u) < 0` for every independent pair. -/
def NegCurved (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric h p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

def Result : Prop :=
  ¬ ∃ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, NegDefSmoothForm h ∧ NegCurved h
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:21:13: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  fderiv ?m.101 (-?m.97) ?m.113
in the target expression
  (((fderiv ℝ (fun y => -G y) y) a) b) c = -(((fderiv ℝ G y) a) b) c

case inl
G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ
y a b c : HopfV
hd : DifferentiableAt ℝ G y
⊢ (((fderiv ℝ (fun y => -G y) y) a) b) c = -(((fderiv ℝ G y) a) b) c
Proof.lean:21:13: error: Application type mismatch: The argument
  DifferentiableAt.hasFDerivAt hd
has type
  HasFDerivAt G (fderiv ℝ G y) y
but is expected to have type
  HasFDerivAt ?m.97 ?m.98 ?m.113
in the application
  HasFDerivAt.neg (DifferentiableAt.hasFDerivAt hd)

