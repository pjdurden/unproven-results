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

-- @@ Proof
open Metric

lemma curv_w0 (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV) :
    hopfCoordCurv Γ y u v 0 = 0 := by
  simp [hopfCoordCurv]

lemma curv_00 (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y w : HopfV) :
    hopfCoordCurv Γ y 0 0 w = 0 := by
  simp [hopfCoordCurv]

lemma curvOp_zero (G : HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV) :
    hopfCurvOp G Γ y u v 0 0 = G (hopfCoordCurv Γ y u v v) u := by
  simp [hopfCurvOp, curv_w0, curv_00]

lemma wedge_ne (u v : HopfV) (h : LinearIndependent ℝ ![u, v]) :
    ∃ φ ψ : HopfV →L[ℝ] ℝ, φ u * ψ v - φ v * ψ u ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hu : u ≠ 0 := by simpa using h.ne_zero 0
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hu
  have hvc : v - (φ v / φ u) • u = 0 := by
    by_contra hne
    obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
    apply hψ
    have h1 := hcon φ ψ
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hφ]
    linear_combination h1
  have h2 := (LinearIndependent.pair_iff.1 h) (-(φ v / φ u)) 1
    (by rw [one_smul, neg_smul, neg_add_eq_sub]; exact hvc)
  exact one_ne_zero h2.2

theorem main : Hypothesis → Result := by
  intro hH ⟨g, hg, hpco⟩
  apply hH
  refine ⟨g, hg, fun p => ?_⟩
  obtain ⟨Γ, hΓs, hΓc, hpos⟩ := hpco p
  refine ⟨Γ, hΓs, hΓc, fun u v huv => ?_⟩
  obtain ⟨φ, ψ, hφψ⟩ := wedge_ne u v huv
  have hb : hopfBivNe u v 0 0 := ⟨φ, ψ, by simpa using hφψ⟩
  have h := hpos u v 0 0 hb
  rw [curvOp_zero] at h
  exact h
