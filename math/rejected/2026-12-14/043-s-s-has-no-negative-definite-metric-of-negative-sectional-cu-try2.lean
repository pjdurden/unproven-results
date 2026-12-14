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
/-- `g` is a smooth field of negative definite symmetric bilinear forms on `S² × S²`. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- `S² × S²` carries no smooth negative definite metric whose Levi-Civita curvature
satisfies `⟨R(u,v)v,u⟩ < 0` for all independent `u, v` (negative sectional curvature). -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
        hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

-- @@ Proof
theorem coordMetric_neg (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (fun x => -g x) p = -hopfCoordMetric g p := by
  funext y
  rw [Pi.neg_apply]
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  rfl

theorem fderiv_neg_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (y u : E) :
    fderiv ℝ (fun x => -f x) y u = -(fderiv ℝ f y u) := by
  have hf : (fun x => -f x) = -f := rfl
  rw [hf, fderiv_neg]
  rfl

theorem christoffel_neg (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV)
    (h : HopfIsChristoffel G Γ U) : HopfIsChristoffel (-G) Γ U := by
  intro y hy u w z
  have h1 := h y hy u w z
  have e : ∀ a : HopfV, fderiv ℝ (-G) y a = -(fderiv ℝ G y a) :=
    fun a => fderiv_neg_apply' G y a
  rw [e u, e w, e z]
  simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
  linarith

theorem main : Hypothesis → Result := by
  intro hH
  rintro ⟨g, ⟨hsym, hneg, hsm⟩, hcurv⟩
  refine hH ⟨fun x => -g x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [ContinuousLinearMap.neg_apply, hsym x u v]
  · intro x u hu
    have := hneg x u hu
    simp only [ContinuousLinearMap.neg_apply]
    linarith
  · intro p
    rw [coordMetric_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓc, hpos⟩ := hcurv p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · rw [coordMetric_neg]
      exact christoffel_neg _ Γ _ hΓc
    · intro u v huv
      rw [coordMetric_neg]
      have := hpos u v huv
      simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
      linarith

theorem reverse : Result → Hypothesis := by
  intro hR
  rintro ⟨g, ⟨hsym, hpd, hsm⟩, hcurv⟩
  refine hR ⟨fun x => -g x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [ContinuousLinearMap.neg_apply, hsym x u v]
  · intro x u hu
    have := hpd x u hu
    simp only [ContinuousLinearMap.neg_apply]
    linarith
  · intro p
    rw [coordMetric_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓc, hpos⟩ := hcurv p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · rw [coordMetric_neg]
      exact christoffel_neg _ Γ _ hΓc
    · intro u v huv
      rw [coordMetric_neg]
      have := hpos u v huv
      simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
      linarith
