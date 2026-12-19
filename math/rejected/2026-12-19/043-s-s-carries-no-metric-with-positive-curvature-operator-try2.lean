-- @@ Hyp
open Metric

/-- The model 2-dimensional Euclidean space. -/
abbrev HopfE2 := EuclideanSpace ℝ (Fin 2)

/-- The round unit 2-sphere in `ℝ³`, with Mathlib's smooth manifold structure. -/
abbrev HopfS2 := sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

instance hopfFact3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The four-manifold `S² × S²`. -/
abbrev HopfM := HopfS2 × HopfS2

/-- The model vector space of `S² × S²` (each tangent space is this space). -/
abbrev HopfV := HopfE2 × HopfE2

/-- The model with corners of `S² × S²` (no boundary: its range is everything). -/
abbrev HopfI : ModelWithCorners ℝ HopfV (ModelProd HopfE2 HopfE2) :=
  (modelWithCornersSelf ℝ HopfE2).prod (modelWithCornersSelf ℝ HopfE2)

/-- A field of bilinear forms `g x` on the tangent spaces `T_x M`, using Mathlib's
identification `T_x M = HopfV` given by the chart at `x`. This is the metric written in
the chart at `p`, at the coordinate point `y`. -/
def hopfCoordMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (y : HopfV) :
    HopfV →L[ℝ] HopfV →L[ℝ] ℝ :=
  let q := (extChartAt HopfI p).symm y
  let T : HopfV →L[ℝ] HopfV :=
    fderiv ℝ ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y
  (g q).bilinearComp T T

/-- `g` is a smooth (C^∞) Riemannian metric on `S² × S²`: it is symmetric, positive
definite, and smooth in every chart. -/
def HopfIsSmoothMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → 0 < g x u u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- `Γ` gives the Christoffel symbols of the Levi-Civita connection of the coordinate
metric `G` on `U` (Koszul formula: `G(Γ(u,w), z) = ½(∂_u G(w,z) + ∂_w G(u,z) − ∂_z G(u,w))`). -/
def HopfIsChristoffel (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV) : Prop :=
  ∀ y ∈ U, ∀ u w z : HopfV,
    G y (Γ y u w) z =
      (1 / 2 : ℝ) * (fderiv ℝ G y u w z + fderiv ℝ G y w u z - fderiv ℝ G y z u w)

/-- Riemann curvature in coordinates, `R(u,v)w = ∇_u∇_v w − ∇_v∇_u w` for coordinate
(constant) fields. -/
def hopfCoordCurv (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v w : HopfV) : HopfV :=
  fderiv ℝ Γ y u v w - fderiv ℝ Γ y v u w + Γ y u (Γ y v w) - Γ y v (Γ y u w)

/-- The metric `g` has strictly positive sectional curvature at every point:
`⟨R(u,v)v, u⟩ > 0` for every pair of linearly independent tangent vectors. -/
def HopfPositiveSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- Hopf conjecture: `S² × S²` admits no smooth Riemannian metric of positive
sectional curvature. -/
def Hypothesis : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧ HopfPositiveSectional g

-- @@ Stmt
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

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH hR
  obtain ⟨g, hg, hpos⟩ := hR
  have hg' := hg
  obtain ⟨hsym, hposd, -⟩ := hg'
  refine hH ⟨g, hg, ?_⟩
  intro p
  obtain ⟨Γ, h1, h2, h3⟩ := hpos p
  refine ⟨Γ, h1, h2, fun u v hli => ?_⟩
  rw [LinearIndependent.pair_iff] at hli
  have hv : v ≠ 0 := by
    intro hv0
    have := hli 0 1 (by rw [hv0]; simp)
    exact one_ne_zero this.2
  have hc : 0 < g p v v := hposd p v hv
  have hw : g p v v • u - g p u v • v ≠ 0 := by
    intro h
    have := hli (g p v v) (-(g p u v)) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    exact hc.ne' this.1
  have hgw := hposd p _ hw
  have expand : g p (g p v v • u - g p u v • v) (g p v v • u - g p u v • v)
      = g p v v * (g p u u * g p v v - g p u v * g p u v) := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hsym p v u]
    ring
  have h1' : 0 < g p v v * (g p u u * g p v v - g p u v * g p u v) := by
    rw [← expand]; exact hgw
  have hX : 0 < g p u u * g p v v - g p u v * g p u v := by
    by_contra hX
    push_neg at hX
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hX]
  have hnz : ∃ φ ψ : HopfV →L[ℝ] ℝ, hopfBivPair φ ψ u v 0 0 ≠ 0 := by
    refine ⟨g p u, g p v, ?_⟩
    unfold hopfBivPair
    rw [hsym p v u]
    simp only [map_zero, mul_zero, zero_mul, sub_zero, add_zero]
    exact ne_of_gt hX
  have key := h3 u v 0 0 hnz
  have e : hopfCurvOpForm (hopfCoordMetric g p (extChartAt HopfI p p)) Γ
      (extChartAt HopfI p p) u v 0 0 =
      hopfCoordMetric g p (extChartAt HopfI p p)
        (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u := by
    simp [hopfCurvOpForm, hopfCoordCurv]
  rw [e] at key
  exact key
