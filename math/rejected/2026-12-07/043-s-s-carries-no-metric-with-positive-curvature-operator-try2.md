# S² × S² carries no metric with positive curvature operator

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [043-s-s-carries-no-metric-with-positive-curvature-operator-try2.lean](043-s-s-carries-no-metric-with-positive-curvature-operator-try2.lean)

## Result
No smooth Riemannian metric on S² × S² has a positive definite curvature operator.

The curvature operator acts on bivectors. For a bivector ω = Σᵢ uᵢ ∧ vᵢ, its quadratic form is ⟨𝓡ω, ω⟩ = Σᵢ Σⱼ R(uᵢ, vᵢ, vⱼ, uⱼ), computed in the chart at each point p using the Levi-Civita Christoffel symbols. Positive definite means that ⟨𝓡ω, ω⟩ > 0 for every nonzero ω.

The Lean statement states "ω ≠ 0" without any exterior algebra. It says that some pair of linear functionals a, b gives Σᵢ (a(uᵢ) b(vᵢ) − a(vᵢ) b(uᵢ)) ≠ 0. In finite dimensions, Λ²V and Λ²V* pair perfectly, so this is exactly ω ≠ 0.

## How it follows from the hypothesis
1. **Strict Cauchy–Schwarz (`gram_pos`).** Let B be a symmetric, positive definite bilinear form and let u, v be linearly independent. Set w = B(u,u)·v − B(u,v)·u. Then w ≠ 0, because its v-coefficient is B(u,u) > 0 and u, v are independent. Expanding gives B(w,w) = B(u,u)·(B(u,u)B(v,v) − B(u,v)²). Since B(w,w) > 0 and B(u,u) > 0, the Gram determinant is positive.
2. **A plane gives a nonzero simple bivector.** Let a = g_p(u, ·) and b = g_p(v, ·). Then a(u)b(v) − a(v)b(u) is the Gram determinant of u, v under g_p. By step 1 it is nonzero, so the one-term bivector u ∧ v counts as nonzero.
3. **Curvature operator to sectional curvature.** Apply the positivity of the curvature operator to the one-term family (n = 1). The double sum collapses to R(u,v,v,u) = ⟨R(u,v)v, u⟩ at the chart centre, so this quantity is positive. The same Christoffel symbols Γ also satisfy the smoothness and Koszul conditions. So the metric meets the formal definition `HopfPositiveSectional`.
4. A metric with positive curvature operator would therefore be a smooth metric of positive sectional curvature on S² × S². The Hypothesis rules that out.

## Why the hypothesis is needed
This is a weakening of the Hypothesis, with the same limitation that got the previous result rejected. Positive curvature operator is the stronger condition. The Result only says that this stronger condition fails on S² × S², and the proof gets there by reducing it to the sectional-curvature statement the Hypothesis forbids. The only extra work is in steps 1 to 3. Nothing in the argument gives curvature information about S² × S² beyond what the Hypothesis supplies.

The Result is also already known in mathematics. Classical results show that a compact simply connected manifold with positive curvature operator is a homotopy sphere, and S² × S² is not one. So a proof without the Hypothesis exists in principle, using theorems Mathlib does not have. That makes the Result less novel than the rules ask for, and it may be rejected on the same grounds as before. Within what Mathlib can carry, the Hypothesis is the only route used here.

```lean
open Metric

/-- The curvature 4-tensor `R(u,v,w,z) = ⟨R(u,v)w, z⟩` at the centre of the chart at `p`. -/
def hopfRiem (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (p : HopfM) (u v w z : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p) (hopfCoordCurv Γ (extChartAt HopfI p p) u v w) z

/-- The bivector `∑ uᵢ ∧ vᵢ` is nonzero: some pair of covectors detects it. -/
def HopfBivectorNe (n : ℕ) (u v : Fin n → HopfV) : Prop :=
  ∃ a b : Module.Dual ℝ HopfV, ∑ i, (a (u i) * b (v i) - a (v i) * b (u i)) ≠ 0

/-- `g` has positive definite curvature operator: `⟨𝓡 ω, ω⟩ > 0` for every nonzero
bivector `ω = ∑ uᵢ ∧ vᵢ`, at the centre of every chart, with Levi-Civita Christoffel symbols. -/
def HopfPositiveCurvOp (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ (n : ℕ) (u v : Fin n → HopfV), HopfBivectorNe n u v →
      0 < ∑ i, ∑ j, hopfRiem g Γ p (u i) (v i) (v j) (u j)

/-- No smooth Riemannian metric on `S² × S²` has positive curvature operator. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g → ¬ HopfPositiveCurvOp g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` says what the English says: no smooth metric on S²×S² has a positive-definite curvature operator. `HopfBivectorNe` is a fair way to write "ω ≠ 0", because Λ²V and Λ²V* pair perfectly in finite dimensions. The quadratic form ∑ᵢ∑ⱼ R(uᵢ,vᵢ,vⱼ,uⱼ) has the right sign for the convention R(u,v)w = ∇ᵤ∇ᵥw − ∇ᵥ∇ᵤw, which is the one `HopfPositiveSectional` uses. It also depends only on ω, since R is multilinear and antisymmetric. The English adds commentary but claims nothing more than the Lean.
- **Not from the wild part.** Positive curvature operator implies positive sectional curvature directly: take n = 1 and ω = u∧v. So the Result is a special case of the Hypothesis. The only work is a Cauchy–Schwarz/Gram lemma and unpacking definitions, and the Hypothesis is used purely as a black box. The submission admits this itself.
- **The Result is classical and holds without the Hypothesis:**
  - **Bochner / Gallot–Meyer:** positive curvature operator forces b₂ = 0. But b₂(S²×S²) = 2.
  - **Hamilton (1986):** a compact 4-manifold with positive curvature operator is diffeomorphic to S⁴ or RP⁴.
  - **Micallef–Moore (1988):** a compact simply connected manifold with positive isotropic curvature is a homotopy sphere, and a positive curvature operator implies positive isotropic curvature.
  - **Böhm–Wilking (Annals 2008):** compact manifolds with a positive (even 2-positive) curvature operator are space forms.
- **Verdict:** discard. It is a trivial weakening of the Hypothesis, and the statement has been known for decades. It is the same flaw that got the previous submission rejected.

Sources:
- [Böhm–Wilking, Manifolds with positive curvature operators are space forms (arXiv)](https://arxiv.org/abs/math/0606187v1)
- [Annals of Math 167(3), 2008](https://annals.math.princeton.edu/2008/167-3/p10)
- [Petersen paper (UCLA)](https://www.math.ucla.edu/~petersen/Papers/57.pdf)
- [Hopf conjectures (Wikipedia)](https://en.wikipedia.org/wiki/Hopf_conjectures)
