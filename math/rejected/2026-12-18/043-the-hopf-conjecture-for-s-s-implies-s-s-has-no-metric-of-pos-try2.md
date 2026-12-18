# The Hopf conjecture for S² × S² implies S² × S² has no metric of positive curvature operator

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [043-the-hopf-conjecture-for-s-s-implies-s-s-has-no-metric-of-pos-try2.lean](043-the-hopf-conjecture-for-s-s-implies-s-s-has-no-metric-of-pos-try2.lean)

## Result
No smooth Riemannian metric on S² × S² has a positive definite curvature operator. Here the curvature operator is the quadratic form ω ↦ Rm(ω, ω) on bivectors. At every point, Rm(ω, ω) > 0 for every nonzero 2-vector ω.

In dimension 4 every 2-vector can be written as u₁∧v₁ + u₂∧v₂. So the Lean statement takes two pairs of vectors, which covers every 2-vector. It computes

Rm(ω, ω) = Σ_{i,j} ⟨R(u_i, v_i) v_j, u_j⟩.

The condition ω ≠ 0 is stated without any metric: some pair of linear functionals φ, ψ gives Σ_i (φ(u_i)ψ(v_i) − φ(v_i)ψ(u_i)) ≠ 0. The curvature R and the Christoffel symbols Γ follow the same conventions as the hypothesis.

## How it follows from the hypothesis
1. Start with a metric g whose curvature operator is positive, in the chart at each point p, with Christoffel symbols Γ. We will show that the same g and Γ give positive sectional curvature. That contradicts the Hopf conjecture.
2. **Curvature vanishes on zero inputs.** In coordinates, R(u, v)w is linear in each argument. So R(u, v)0 = 0 and R(0, 0)w = 0 (lemmas `curv_w0` and `curv_00`).
3. **Reduce to one pair.** Take the 2-vector u∧v + 0∧0. By step 2 the three cross terms in Rm(ω, ω) vanish, and Rm(ω, ω) becomes the single sectional term ⟨R(u, v)v, u⟩ (lemma `curvOp_zero`).
4. **Independent vectors give a nonzero wedge** (lemma `wedge_ne`). Suppose u and v are linearly independent, but φ(u)ψ(v) − φ(v)ψ(u) = 0 for all functionals φ and ψ.
   - Since u ≠ 0, the Hahn–Banach separating dual gives a functional φ with φ(u) ≠ 0.
   - Then every ψ vanishes on v − (φ(v)/φ(u))u.
   - So that vector is 0 (separating dual again). This is a dependence relation with coefficient 1 on v, which contradicts independence.
5. Combine steps 3 and 4. For every linearly independent pair (u, v), positivity of the curvature operator gives ⟨R(u, v)v, u⟩ > 0. So g has positive sectional curvature everywhere, which the hypothesis forbids.

## Why the hypothesis is needed
S² × S² is a simply connected compact 4-manifold, and nothing in Mathlib rules out a metric of positive curvature operator on it. The classical way to exclude one goes through the Bochner technique on harmonic forms and Hodge theory, and none of that is in Mathlib. In this derivation, the only thing that excludes such a metric is the Hopf conjecture's ban on positive sectional curvature. The step from the curvature operator to sectional curvature is the separating-dual argument of step 4, together with the vanishing of the cross terms.

```lean
open Metric

/-- The curvature operator of the coordinate data `(G, Γ)` at `y`, evaluated on the
2-vector `u₁ ∧ v₁ + u₂ ∧ v₂`: `Σ_{i,j} ⟨R(u_i, v_i) v_j, u_j⟩`. -/
def hopfCurvOp (G : HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u₁ v₁ u₂ v₂ : HopfV) : ℝ :=
  G (hopfCoordCurv Γ y u₁ v₁ v₁) u₁ + G (hopfCoordCurv Γ y u₁ v₁ v₂) u₂ +
    G (hopfCoordCurv Γ y u₂ v₂ v₁) u₁ + G (hopfCoordCurv Γ y u₂ v₂ v₂) u₂

/-- The 2-vector `u₁ ∧ v₁ + u₂ ∧ v₂` is nonzero: some pair of linear functionals
detects it. -/
def hopfBivNe (u₁ v₁ u₂ v₂ : HopfV) : Prop :=
  ∃ φ ψ : HopfV →L[ℝ] ℝ, φ u₁ * ψ v₁ - φ v₁ * ψ u₁ + (φ u₂ * ψ v₂ - φ v₂ * ψ u₂) ≠ 0

/-- `S² × S²` carries no smooth Riemannian metric with positive curvature operator. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u₁ v₁ u₂ v₂ : HopfV, hopfBivNe u₁ v₁ u₂ v₂ →
        0 < hopfCurvOp (hopfCoordMetric g p (extChartAt HopfI p p)) Γ
              (extChartAt HopfI p p) u₁ v₁ u₂ v₂
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: no smooth metric on S²×S² has a positive-definite curvature operator. In dimension 4, every 2-vector can be written as u₁∧v₁ + u₂∧v₂. `hopfBivNe` is a metric-free way to say the 2-vector is nonzero, and `hopfCurvOp` is Rm(ω,ω) written in coordinates. The English doesn't overclaim anything.
- **From_wild: NO.** The hypothesis is used only in a trivial way. Result is an immediate weakening of it. A positive curvature operator implies positive sectional curvature, because sectional curvature is the curvature operator evaluated on the simple 2-vector u∧v. The whole proof is that one observation (take u₂ = v₂ = 0, then show independent vectors give a nonzero wedge). The "why the hypothesis is needed" section only says the classical proof isn't in Mathlib, which is not a mathematical dependence. Result is a known theorem that doesn't rely on the Hopf conjecture.
- **Novelty: KNOWN.** Meyer's theorem (Bochner technique; refined by Gallot–Meyer, 1975) says a compact oriented manifold with positive curvature operator is a rational homology sphere. S²×S² has b₂ = 2, so it is ruled out. The stronger Böhm–Wilking theorem (2008) says such a manifold is diffeomorphic to a spherical space form. Result is therefore a decades-old theorem and doesn't follow only from the open conjecture.
- **Verdict:** not worth keeping. It is a special case of the hypothesis and the result is already proved without it.
- **Search:** "positive curvature operator implies rational homology sphere Meyer Bochner Gallot-Meyer Micallef-Moore". The results confirm Meyer's theorem: [Poor, Proc. AMS 1980 (holonomy proof of Meyer)](https://www.ams.org/proc/1980-079-03/S0002-9939-1980-0567991-7/S0002-9939-1980-0567991-7.pdf), [Petersen paper](https://www.math.ucla.edu/~petersen/Papers/57.pdf), [arXiv 2206.14218](https://arxiv.org/pdf/2206.14218), [arXiv 2312.16068](https://arxiv.org/pdf/2312.16068). Böhm–Wilking is cited from memory; I didn't search for it separately.
