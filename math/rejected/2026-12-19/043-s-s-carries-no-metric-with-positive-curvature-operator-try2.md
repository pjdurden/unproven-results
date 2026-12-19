# S² × S² carries no metric with positive curvature operator

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [043-s-s-carries-no-metric-with-positive-curvature-operator-try2.lean](043-s-s-carries-no-metric-with-positive-curvature-operator-try2.lean)

## Result

No smooth Riemannian metric on S² × S² has a positive definite curvature operator. Here is what that means. Take any point and any nonzero 2-vector ω at that point. In dimension 4 every 2-vector can be written as ω = u₁∧v₁ + u₂∧v₂. The curvature quadratic form is Q(ω) = Σ_{a,b} ⟨R(u_a,v_a)v_b, u_b⟩. The claim is that Q cannot be strictly positive at every point on every nonzero ω.

Nonvanishing of ω is stated without using the metric. It means some pair of covectors φ, ψ pairs nontrivially with ω: Σ_a (φ(u_a)ψ(v_a) − φ(v_a)ψ(u_a)) ≠ 0. Curvature is computed in the chart at each point, from the smooth Levi-Civita Christoffel field fixed by the Koszul formula. This is the same setup the hypothesis uses.

## How it follows from the hypothesis

1. Suppose g is a smooth metric with positive curvature operator. We show that g has positive sectional curvature, which contradicts the hypothesis.
2. Fix a point p. Take the smooth Christoffel field Γ that the curvature-operator assumption gives at p. Its smoothness and its Koszul property are exactly what the sectional-curvature condition asks for.
3. Take linearly independent u, v. Look at the 2-vector u∧v + 0∧0. The terms with a zero slot vanish, because R is multilinear and so is the metric. So Q(u∧v + 0∧0) reduces to ⟨R(u,v)v, u⟩, which is the numerator of the sectional curvature.
4. To apply the assumption we need u∧v ≠ 0. We show this using the covectors φ = g_p(u, ·) and ψ = g_p(v, ·). The pairing then equals g(u,u)g(v,v) − g(u,v)². This is strictly positive by a strict Cauchy–Schwarz argument. Set w = g(v,v)u − g(u,v)v. Then w ≠ 0 by linear independence, and expanding g(w,w) gives g(v,v)·(g(u,u)g(v,v) − g(u,v)²) > 0.
5. So ⟨R(u,v)v, u⟩ > 0 at every point for every 2-plane. That contradicts the hypothesis.

## Why the hypothesis is needed

Ruling out positive curvature operator on S² × S² is a deep fact. Known proofs go through heavy global analysis: either Ricci flow, or minimal-surface methods that classify such manifolds as spherical space forms. None of that is in Mathlib. Local computation in charts says nothing global about S² × S²: the curvature condition is open and pointwise, and the product metric already has nonnegative curvature operator. The only global input in the proof is the hypothesis. The rest of the argument is multilinear algebra plus the strict Cauchy–Schwarz inequality.

```lean
/-- Pairing of the 2-vector `u₁∧v₁ + u₂∧v₂` with the covector pair `φ, ψ`; the 2-vector is
nonzero iff some pair gives a nonzero value. -/
def hopfBivPair (φ ψ : HopfV →L[ℝ] ℝ) (u₁ v₁ u₂ v₂ : HopfV) : ℝ :=
  (φ u₁ * ψ v₁ - φ v₁ * ψ u₁) + (φ u₂ * ψ v₂ - φ v₂ * ψ u₂)

/-- Curvature-operator quadratic form `Q(u₁∧v₁ + u₂∧v₂) = Σ_{a,b} G(R(u_a,v_a)v_b, u_b)`. -/
def hopfCurvOpForm (G : HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u₁ v₁ u₂ v₂ : HopfV) : ℝ :=
  G (hopfCoordCurv Γ y u₁ v₁ v₁) u₁ + G (hopfCoordCurv Γ y u₁ v₁ v₂) u₂ +
  G (hopfCoordCurv Γ y u₂ v₂ v₁) u₁ + G (hopfCoordCurv Γ y u₂ v₂ v₂) u₂

/-- `g` has positive definite curvature operator at every point (every 2-vector in
dimension 4 has the form `u₁∧v₁ + u₂∧v₂`). -/
def HopfPositiveCurvOp (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u₁ v₁ u₂ v₂ : HopfV, (∃ φ ψ : HopfV →L[ℝ] ℝ, hopfBivPair φ ψ u₁ v₁ u₂ v₂ ≠ 0) →
      0 < hopfCurvOpForm (hopfCoordMetric g p (extChartAt HopfI p p)) Γ
            (extChartAt HopfI p p) u₁ v₁ u₂ v₂

/-- `S² × S²` admits no smooth Riemannian metric with positive curvature operator. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧ HopfPositiveCurvOp g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches the Lean statement of Result. Each 2-vector in dimension 4 can be written as u₁∧v₁ + u₂∧v₂. The test for a nonzero 2-vector is metric-free: some pair of covectors pairs nontrivially with it. Q(ω) is the standard curvature-operator form. Its sign convention, R(u,v)w = ∇_u∇_v w − ∇_v∇_u w, agrees with the sectional-curvature condition in Hypothesis. The English adds nothing beyond the Lean.

**From the wild part.** No. Result is a special case of the hypothesis. A positive curvature operator implies positive sectional curvature, so Result is just the contrapositive applied to a stronger assumption. The derivation uses the hypothesis only as an instantiated black box, with u∧v + 0∧0 plus Cauchy–Schwarz.

It is also a classical theorem. Hamilton (1986, J. Differential Geom. 24) used Ricci flow to show that a compact 4-manifold with positive curvature operator is diffeomorphic to S⁴ or RP⁴. S²×S² is neither, since χ = 4 and H² ≠ 0. Later results go further still: Micallef–Moore (positive isotropic curvature), Böhm–Wilking, and the Chen–Tang–Zhu PIC classification. So the "wild" Hopf conjecture is not needed. Only Mathlib lacks a proof, and that is a formalization gap, not mathematics.

The writeup's own "Why the hypothesis is needed" section admits that known proofs exist through Ricci flow and minimal surfaces. That is the giveaway.

**Novelty.** Known since 1986. One search: "Hamilton four-manifolds with positive curvature operator diffeomorphic S^4 RP^4".

**Verdict:** not worth keeping. It is a trivial weakening of the conjecture to a statement that is already a theorem.

Sources:
- [Hamilton, Four-manifolds with positive curvature operator (JDG 24, 1986)](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-24/issue-2/Four-manifolds-with-positive-curvature-operator/10.4310/jdg/1214440433.pdf)
- [Cao–Zhu, Hamilton–Perelman's proof (restates the S⁴/RP⁴ corollary)](https://arxiv.org/pdf/math/0612069)
- [Chen–Tang–Zhu, Complete classification of compact four-manifolds with PIC](https://arxiv.org/pdf/0810.1999)
