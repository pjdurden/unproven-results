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
/-- Riemann curvature in coordinates in the do Carmo / Milnor sign convention,
`R'(u,v)w = ∇_v∇_u w − ∇_u∇_v w`, written out explicitly. -/
def hopfCurvDC (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v w : HopfV) : HopfV :=
  fderiv ℝ Γ y v u w - fderiv ℝ Γ y u v w + Γ y v (Γ y u w) - Γ y u (Γ y v w)

/-- No smooth metric on `S² × S²` has positive sectional curvature `⟨v, R'(u,v)u⟩ > 0`
in the do Carmo convention. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
        0 < hopfCoordMetric g p (extChartAt HopfI p p) v
              (hopfCurvDC Γ (extChartAt HopfI p p) u v u)

-- @@ Proof
lemma li_swap {a b : HopfV} (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ ![b, a] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  obtain ⟨h1, h2⟩ := h t s (by rw [add_comm]; exact hst)
  exact ⟨h2, h1⟩

lemma coordMetric_symm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (hs : ∀ x u v, g x u v = g x v u) (p : HopfM) (y x z : HopfV) :
    hopfCoordMetric g p y x z = hopfCoordMetric g p y z x := by
  unfold hopfCoordMetric
  simp only [ContinuousLinearMap.bilinearComp_apply]
  exact hs _ _ _

theorem main : Hypothesis → Result := by
  intro hH hex
  obtain ⟨g, hg, hpos⟩ := hex
  apply hH
  refine ⟨g, hg, fun p => ?_⟩
  obtain ⟨Γ, hΓs, hΓc, hR⟩ := hpos p
  refine ⟨Γ, hΓs, hΓc, fun a b hab => ?_⟩
  have h1 := hR b a (li_swap hab)
  rw [coordMetric_symm g hg.1]
  exact h1

theorem reverse : Result → Hypothesis := by
  intro hR hex
  obtain ⟨g, hg, hpos⟩ := hex
  apply hR
  refine ⟨g, hg, fun p => ?_⟩
  obtain ⟨Γ, hΓs, hΓc, hP⟩ := hpos p
  refine ⟨Γ, hΓs, hΓc, fun u v huv => ?_⟩
  have h1 := hP v u (li_swap huv)
  rw [coordMetric_symm g hg.1]
  exact h1
