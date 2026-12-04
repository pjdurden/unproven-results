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
/-- `h` is a smooth negative-definite symmetric bilinear field on `S² × S²`
(a signature (0,4) metric), smooth in every chart. -/
def HopfIsSmoothNegMetric (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  (∀ x u, u ≠ 0 → h x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The curvature numerator `⟨R(u,v)v,u⟩_h` of `h` is strictly negative on every
independent pair, at the centre of every chart, with Levi-Civita Christoffel symbols. -/
def HopfNegSectional (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric h p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

/-- No smooth negative-definite metric on `S² × S²` has everywhere negative
curvature numerator. -/
def Result : Prop :=
  ¬ ∃ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric h ∧ HopfNegSectional h

-- @@ Proof
theorem coord_neg_apply (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (y u v : HopfV) :
    hopfCoordMetric (-g) p y u v = -(hopfCoordMetric g p y u v) := by
  rfl

theorem coord_neg (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (-g) p = -(hopfCoordMetric g p) := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [coord_neg_apply]
  rfl

theorem coord_neg_fun (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (-g) p = fun y => -(hopfCoordMetric g p y) := by
  rw [coord_neg]
  rfl

theorem fderiv_coord_neg_apply (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM)
    (y u w z : HopfV) :
    fderiv ℝ (hopfCoordMetric (-g) p) y u w z = -(fderiv ℝ (hopfCoordMetric g p) y u w z) := by
  rw [coord_neg_fun]
  first
    | (rw [fderiv_neg]
       first
         | rfl
         | simp only [ContinuousLinearMap.neg_apply])
    | simp [fderiv_neg]

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result HopfIsSmoothNegMetric HopfNegSectional HopfIsChristoffel
  rintro ⟨g, ⟨hsym, hneg, hsm⟩, hcurv⟩
  apply hH
  unfold HopfIsSmoothMetric HopfPositiveSectional HopfIsChristoffel
  refine ⟨-g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    show -(g x u v) = -(g x v u)
    rw [hsym x u v]
  · intro x u hu
    have := hneg x u hu
    show 0 < -(g x u u)
    linarith
  · intro p
    rw [coord_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓc, hΓk⟩ := hcurv p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · intro y hy u w z
      simp only [coord_neg_apply, fderiv_coord_neg_apply]
      have := hΓc y hy u w z
      linarith
    · intro u v hli
      have := hΓk u v hli
      rw [coord_neg_apply]
      linarith

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result HopfIsSmoothNegMetric HopfNegSectional HopfIsChristoffel at hR
  unfold Hypothesis HopfIsSmoothMetric HopfPositiveSectional HopfIsChristoffel
  rintro ⟨g, ⟨hsym, hpos, hsm⟩, hcurv⟩
  apply hR
  refine ⟨-g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    show -(g x u v) = -(g x v u)
    rw [hsym x u v]
  · intro x u hu
    have := hpos x u hu
    show -(g x u u) < 0
    linarith
  · intro p
    rw [coord_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓc, hΓk⟩ := hcurv p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · intro y hy u w z
      simp only [coord_neg_apply, fderiv_coord_neg_apply]
      have := hΓc y hy u w z
      linarith
    · intro u v hli
      have := hΓk u v hli
      rw [coord_neg_apply]
      linarith
