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
/-- `h` is a smooth negative-definite symmetric form field on `S² × S²`. -/
def NegDefSmoothForm (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  (∀ x u, u ≠ 0 → h x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The Levi-Civita curvature of `h` satisfies `h(R(u,v)v,u) < 0` for every independent pair. -/
def NegCurved (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric h p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

def Result : Prop :=
  ¬ ∃ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, NegDefSmoothForm h ∧ NegCurved h

-- @@ Proof
lemma coordMetric_neg (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (fun x => -h x) p = fun y => -hopfCoordMetric h p y := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]

lemma fderiv_neg_apply (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (y a b c : HopfV) :
    fderiv ℝ (fun y => -G y) y a b c = -(fderiv ℝ G y a b c) := by
  first
    | (rw [fderiv_neg]; rfl)
    | (simp only [fderiv_neg]; rfl)
    | simp [fderiv_neg]
    | (rcases em (DifferentiableAt ℝ G y) with hd | hd
       · rw [hd.hasFDerivAt.neg.fderiv]
         rfl
       · have hd' : ¬ DifferentiableAt ℝ (fun y => -G y) y := by
           rwa [differentiableAt_neg_iff]
         rw [fderiv_zero_of_not_differentiableAt hd,
           fderiv_zero_of_not_differentiableAt hd']
         simp)

lemma christoffel_neg (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV)
    (hG : HopfIsChristoffel G Γ U) : HopfIsChristoffel (fun y => -G y) Γ U := by
  intro y hy u w z
  have h1 := hG y hy u w z
  rw [fderiv_neg_apply G y, fderiv_neg_apply G y, fderiv_neg_apply G y]
  have e0 : (fun y => -G y) y (Γ y u w) z = -(G y (Γ y u w) z) := rfl
  rw [e0]
  linarith [h1]

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis HopfIsSmoothMetric HopfPositiveSectional at hyp
  unfold Result NegDefSmoothForm NegCurved
  rintro ⟨h, ⟨hs, hn, hsm⟩, hc⟩
  refine hyp ⟨fun x => -h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [neg_apply, hs x u v]
  · intro x u hu
    simp only [neg_apply]
    linarith [hn x u hu]
  · intro p
    rw [coordMetric_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓK, hcv⟩ := hc p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · rw [coordMetric_neg]
      exact christoffel_neg _ _ _ hΓK
    · intro u v hli
      rw [coordMetric_neg]
      simp only [neg_apply]
      linarith [hcv u v hli]

theorem reverse : Result → Hypothesis := by
  intro hres
  unfold Result NegDefSmoothForm NegCurved at hres
  unfold Hypothesis HopfIsSmoothMetric HopfPositiveSectional
  rintro ⟨g, ⟨hs, hp, hsm⟩, hc⟩
  refine hres ⟨fun x => -g x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [neg_apply, hs x u v]
  · intro x u hu
    simp only [neg_apply]
    linarith [hp x u hu]
  · intro p
    rw [coordMetric_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓs, hΓK, hcv⟩ := hc p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · rw [coordMetric_neg]
      exact christoffel_neg _ _ _ hΓK
    · intro u v hli
      rw [coordMetric_neg]
      simp only [neg_apply]
      linarith [hcv u v hli]
