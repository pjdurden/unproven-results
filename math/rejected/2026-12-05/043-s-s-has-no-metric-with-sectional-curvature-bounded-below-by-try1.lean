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

/-- `g` has sectional curvature at least `κ` at every point, measured in the chart centred
at that point: `⟨R(u,v)v,u⟩ ≥ κ (|u|²|v|² - ⟨u,v⟩²)` for independent `u, v`. -/
def HopfSectionalAtLeast (κ : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      κ * (hopfCoordMetric g p (extChartAt HopfI p p) u u
            * hopfCoordMetric g p (extChartAt HopfI p p) v v
            - hopfCoordMetric g p (extChartAt HopfI p p) u v ^ 2)
        ≤ hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- For no `κ > 0` does `S² × S²` carry a smooth metric with sectional curvature `≥ κ`. -/
def Result : Prop :=
  ∀ κ : ℝ, 0 < κ → ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ,
    HopfIsSmoothMetric g ∧ HopfSectionalAtLeast κ g

-- @@ Proof
open Metric

instance hopfBoundaryless : HopfI.Boundaryless := by
  first
  | infer_instance
  | exact ⟨Set.eq_univ_of_forall fun x => ⟨x, rfl⟩⟩

lemma coord_center (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (u v : HopfV) :
    hopfCoordMetric g p (extChartAt HopfI p p) u v = g p u v := by
  have hq : (extChartAt HopfI p).symm (extChartAt HopfI p p) = p :=
    extChartAt_to_inv (I := HopfI) p
  have hT : fderiv ℝ ((extChartAt HopfI p) ∘ (extChartAt HopfI p).symm)
      (extChartAt HopfI p p) = ContinuousLinearMap.id ℝ HopfV := by
    have hev : ((extChartAt HopfI p) ∘ (extChartAt HopfI p).symm)
        =ᶠ[nhds (extChartAt HopfI p p)] id := by
      filter_upwards [extChartAt_target_mem_nhds (I := HopfI) p] with y hy
      exact (extChartAt HopfI p).right_inv hy
    rw [hev.fderiv_eq, fderiv_id]
  simp only [hopfCoordMetric, hq, hT, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply]
  try rfl

lemma gram_pos (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (u v : HopfV)
    (h : LinearIndependent ℝ ![u, v]) :
    0 < B u u * B v v - B u v ^ 2 := by
  have hu : u ≠ 0 := h.ne_zero 0
  have ha : 0 < B u u := hpos u hu
  have hw : B u u • v - B u v • u ≠ 0 := by
    intro hzero
    have key := Fintype.linearIndependent_iff.1 h ![-(B u v), B u u] (by
      rw [Fin.sum_univ_two]
      show (-(B u v)) • u + (B u u) • v = 0
      calc (-(B u v)) • u + (B u u) • v = B u u • v - B u v • u := by
            rw [neg_smul]; abel
        _ = 0 := hzero)
    exact ha.ne' (key 1)
  have hBw := hpos _ hw
  have expand : B (B u u • v - B u v • u) (B u u • v - B u v • u)
      = B u u * (B u u * B v v - B u v ^ 2) := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination (-(B u u * B u v)) * hsym v u
  rw [expand] at hBw
  by_contra hneg
  push_neg at hneg
  nlinarith

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro κ hκ hex
  obtain ⟨g, hg, hS⟩ := hex
  apply hyp
  refine ⟨g, hg, ?_⟩
  intro p
  obtain ⟨Γ, hΓ, hC, hb⟩ := hS p
  refine ⟨Γ, hΓ, hC, ?_⟩
  intro u v huv
  have hsym : ∀ x y : HopfV, hopfCoordMetric g p (extChartAt HopfI p p) x y
      = hopfCoordMetric g p (extChartAt HopfI p p) y x := by
    intro x y
    rw [coord_center, coord_center]
    exact hg.1 p x y
  have hpos : ∀ x : HopfV, x ≠ 0 → 0 < hopfCoordMetric g p (extChartAt HopfI p p) x x := by
    intro x hx
    rw [coord_center]
    exact hg.2.1 p x hx
  have hgram := gram_pos _ hsym hpos u v huv
  exact lt_of_lt_of_le (mul_pos hκ hgram) (hb u v huv)
