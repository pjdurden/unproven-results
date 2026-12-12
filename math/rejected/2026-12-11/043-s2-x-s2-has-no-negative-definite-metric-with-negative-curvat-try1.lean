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

/-- A smooth negative-definite symmetric field of bilinear forms on `S² × S²`. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The curvature form `⟨R(u,v)v,u⟩_g` of `g` is strictly negative everywhere. -/
def HopfNegativeCurvForm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0

def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧ HopfNegativeCurvForm g

-- @@ Proof
open Metric

lemma coord_neg (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (-g) p = fun y => -(hopfCoordMetric g p y) := by
  funext y
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  simp [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]

lemma fderiv_neg_apply' (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (y v a b : HopfV) :
    fderiv ℝ (fun y => -G y) y v a b = -(fderiv ℝ G y v a b) := by
  have h := fderiv_neg (𝕜 := ℝ) (f := G) (x := y)
  have h2 := congrArg
    (fun L : HopfV →L[ℝ] (HopfV →L[ℝ] HopfV →L[ℝ] ℝ) => L v a b) h
  first
    | exact h2
    | (simp only at h2; rw [h2]; rfl)
    | (convert h2 using 1)

lemma chr_neg {G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ}
    {Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV} {U : Set HopfV}
    (h : HopfIsChristoffel G Γ U) : HopfIsChristoffel (fun y => -G y) Γ U := by
  intro y hy u w z
  have h0 := h y hy u w z
  have k1 := fderiv_neg_apply' G y u w z
  have k2 := fderiv_neg_apply' G y w u z
  have k3 := fderiv_neg_apply' G y z u w
  have lhs : (fun y => -G y) y (Γ y u w) z = -(G y (Γ y u w) z) := rfl
  linarith

theorem main : Hypothesis → Result := by
  rintro hH ⟨g, hg, hneg⟩
  apply hH
  refine ⟨-g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply, hg.1 x u v]
  · intro x u hu
    have := hg.2.1 x u hu
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
    linarith
  · intro p
    rw [coord_neg]
    exact (hg.2.2 p).neg
  · intro p
    obtain ⟨Γ, hΓ, hchr, hc⟩ := hneg p
    refine ⟨Γ, hΓ, ?_, ?_⟩
    · rw [coord_neg]
      exact chr_neg hchr
    · intro u v hl
      rw [coord_neg]
      have := hc u v hl
      simp only [ContinuousLinearMap.neg_apply]
      linarith

theorem reverse : Result → Hypothesis := by
  rintro hR ⟨g, hg, hpos⟩
  apply hR
  refine ⟨-g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply, hg.1 x u v]
  · intro x u hu
    have := hg.2.1 x u hu
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
    linarith
  · intro p
    rw [coord_neg]
    exact (hg.2.2 p).neg
  · intro p
    obtain ⟨Γ, hΓ, hchr, hc⟩ := hpos p
    refine ⟨Γ, hΓ, ?_, ?_⟩
    · rw [coord_neg]
      exact chr_neg hchr
    · intro u v hl
      rw [coord_neg]
      have := hc u v hl
      simp only [ContinuousLinearMap.neg_apply]
      linarith
