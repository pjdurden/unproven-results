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

-- @@ Proof
lemma gram_pos (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u)
    (hpos : ∀ u, u ≠ 0 → 0 < B u u) (u v : HopfV) (h : LinearIndependent ℝ ![u, v]) :
    0 < B u u * B v v - B u v * B v u := by
  have hu : u ≠ 0 := by
    have := h.ne_zero 0
    simpa using this
  have huu := hpos u hu
  have hw0 : (B u u • v - B u v • u : HopfV) ≠ 0 := by
    intro h0
    have h1 : -(B u v) • u + B u u • v = 0 := by
      rw [← h0, neg_smul]; abel
    exact huu.ne' ((LinearIndependent.pair_iff.1 h) _ _ h1).2
  have hww := hpos _ hw0
  have hexp : B (B u u • v - B u v • u) (B u u • v - B u v • u)
      = B u u * (B u u * B v v - B u v * B u v) := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hsym v u]
    ring
  rw [hexp] at hww
  rw [hsym v u]
  by_contra hc
  push_neg at hc
  have := mul_le_mul_of_nonneg_left hc huu.le
  linarith

theorem main : Hypothesis → Result := by
  intro hH g hg hop
  apply hH
  refine ⟨g, hg, ?_⟩
  intro p
  obtain ⟨Γ, hΓ, hC, hpos⟩ := hop p
  refine ⟨Γ, hΓ, hC, ?_⟩
  intro u v huv
  have hbiv : HopfBivectorNe 1 (fun _ => u) (fun _ => v) := by
    unfold HopfBivectorNe
    refine ⟨((g p u : HopfV →L[ℝ] ℝ) : HopfV →ₗ[ℝ] ℝ),
      ((g p v : HopfV →L[ℝ] ℝ) : HopfV →ₗ[ℝ] ℝ), ?_⟩
    simp only [Fin.sum_univ_one, ContinuousLinearMap.coe_coe]
    exact (gram_pos (g p) (hg.1 p) (hg.2.1 p) u v huv).ne'
  have := hpos 1 (fun _ => u) (fun _ => v) hbiv
  simp only [Fin.sum_univ_one] at this
  exact this
