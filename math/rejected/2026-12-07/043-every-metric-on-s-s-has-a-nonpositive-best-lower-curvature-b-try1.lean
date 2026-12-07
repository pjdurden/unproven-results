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
/-- `g` has sectional curvature bounded below by `κ`: in the chart at every point `p`, with
the Levi-Civita Christoffel symbols, `⟨R(u,v)v,u⟩ ≥ κ (|u|²|v|² - ⟨u,v⟩²)` at the center,
for every pair of linearly independent tangent vectors. -/
def HopfCurvBoundedBelow (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (κ : ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      κ * (g p u u * g p v v - g p u v ^ 2) ≤
        hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- Every smooth metric on `S² × S²` has best lower sectional curvature bound `≤ 0`. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∀ κ : ℝ, HopfCurvBoundedBelow g κ → κ ≤ 0

-- @@ Proof
/-- Strict Cauchy-Schwarz for a symmetric positive definite bilinear form. -/
lemma gram_pos (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (u v : HopfV)
    (h : LinearIndependent ℝ ![u, v]) :
    0 < B u u * B v v - B u v ^ 2 := by
  have hu : u ≠ 0 := by simpa using h.ne_zero 0
  have ha : 0 < B u u := hp u hu
  have hw : B u u • v - B u v • u ≠ 0 := by
    intro h0
    have h2 : (-(B u v)) • u + (B u u) • v = 0 := by
      rw [neg_smul, ← h0]
      abel
    have h3 := (LinearIndependent.pair_iff.1 h _ _ h2).2
    exact ha.ne' h3
  have key : B (B u u • v - B u v • u) (B u u • v - B u v • u)
      = B u u * (B u u * B v v - B u v ^ 2) := by
    have h1 : B v u = B u v := hs v u
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, h1]
    ring
  have hpos := hp _ hw
  rw [key] at hpos
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc ha.le]

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro g hg κ hκ
  unfold HopfCurvBoundedBelow at hκ
  by_contra hneg
  push_neg at hneg
  have hps : HopfPositiveSectional g := by
    unfold HopfPositiveSectional
    intro p
    obtain ⟨Γ, hΓ, hC, hb⟩ := hκ p
    refine ⟨Γ, hΓ, hC, fun u v huv => ?_⟩
    have hG := gram_pos (g p) (fun u v => hg.1 p u v) (fun u hu => hg.2.1 p u hu) u v huv
    exact lt_of_lt_of_le (mul_pos hneg hG) (hb u v huv)
  exact hH ⟨g, hg, hps⟩
