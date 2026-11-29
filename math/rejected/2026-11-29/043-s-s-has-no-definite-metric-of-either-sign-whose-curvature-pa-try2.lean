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
/-- `h` is a smooth field of symmetric bilinear forms on `S² × S²`. -/
def SmoothSymForm (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric h p)
    (extChartAt HopfI p).target

/-- The Levi-Civita curvature pairing of `h` has sign `s` on every independent pair. -/
def CurvPairingSign (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (s : ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric h p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < s * hopfCoordMetric h p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

def Result : Prop :=
  ∀ h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, SmoothSymForm h →
    ∀ s : ℝ, s ≠ 0 → (∀ x u, u ≠ 0 → 0 < s * h x u u) → ¬ CurvPairingSign h s

-- @@ Proof
lemma coord_smul (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (s : ℝ) (p : HopfM) :
    hopfCoordMetric (fun x => s • h x) p = fun y => s • hopfCoordMetric h p y := by
  funext y
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  simp [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]

lemma fderiv_smul_gen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (s : ℝ) (hs : s ≠ 0) (y : E) :
    fderiv ℝ (fun y => s • G y) y = s • fderiv ℝ G y := by
  by_cases hd : DifferentiableAt ℝ G y
  · exact (hd.hasFDerivAt.const_smul s).fderiv
  · have hd' : ¬ DifferentiableAt ℝ (fun y => s • G y) y := by
      intro h'
      apply hd
      have h2 : DifferentiableAt ℝ (fun z => s⁻¹ • (s • G z)) y := h'.const_smul s⁻¹
      have e : (fun z => s⁻¹ • (s • G z)) = G := by
        funext z
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    simp

lemma fderiv_smul_ne (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (s : ℝ) (hs : s ≠ 0)
    (y : HopfV) : fderiv ℝ (fun y => s • G y) y = s • fderiv ℝ G y := by
  exact fderiv_smul_gen G s hs y

lemma chr_smul (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV) (s : ℝ) (hs : s ≠ 0)
    (hΓ : HopfIsChristoffel G Γ U) : HopfIsChristoffel (fun y => s • G y) Γ U := by
  intro y hy u w z
  have h1 := hΓ y hy u w z
  rw [fderiv_smul_ne G s hs y]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination s * h1

theorem main : Hypothesis → Result := by
  intro hH h hsm s hs hdef hcurv
  obtain ⟨hsymm, hsmooth⟩ := hsm
  apply hH
  refine ⟨fun x => s • h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [ContinuousLinearMap.smul_apply]
    rw [hsymm x u v]
  · intro x u hu
    simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using hdef x u hu
  · intro p
    rw [coord_smul]
    exact (hsmooth p).const_smul s
  · intro p
    obtain ⟨Γ, hΓs, hΓc, hR⟩ := hcurv p
    refine ⟨Γ, hΓs, ?_, ?_⟩
    · rw [coord_smul]
      exact chr_smul (hopfCoordMetric h p) Γ _ s hs hΓc
    · intro u v huv
      have := hR u v huv
      rw [coord_smul]
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using this
