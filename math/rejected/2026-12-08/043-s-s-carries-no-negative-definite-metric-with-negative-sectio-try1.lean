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
/-- `g` is a smooth field of symmetric negative-definite forms on `S² × S²`. -/
def HopfIsNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- Normalized sectional curvature `⟨R(u,v)v,u⟩ / (G(u,u)G(v,v) - G(u,v)^2)`. -/
def hopfSecCurv (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV) : ℝ :=
  G y (hopfCoordCurv Γ y u v v) u / (G y u u * G y v v - G y u v ^ 2)

/-- Strictly negative normalized sectional curvature at every point. -/
def HopfNegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfSecCurv (hopfCoordMetric g p) Γ (extChartAt HopfI p p) u v < 0

/-- `S² × S²` has no smooth negative-definite metric of negative sectional curvature. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsNegMetric g ∧ HopfNegSectional g

-- @@ Proof
lemma coord_neg (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (y : HopfV) :
    hopfCoordMetric (fun x => -g x) p y = -hopfCoordMetric g p y := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  simp [hopfCoordMetric]

lemma coord_neg_fun (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (fun x => -g x) p = fun y => -hopfCoordMetric g p y :=
  funext (coord_neg g p)

lemma fd_neg_eq (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (y : HopfV) :
    fderiv ℝ (fun y => -G y) y = -fderiv ℝ G y := by
  first
    | exact fderiv_neg
    | exact fderiv_neg (f := G) (x := y)
    | exact fderiv_neg (𝕜 := ℝ) (f := G) (x := y)
    | (convert (fderiv_neg (𝕜 := ℝ) (f := G) (x := y)) using 0)
    | simp [fderiv_neg]

lemma fd_neg_apply (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (y u w z : HopfV) :
    fderiv ℝ (fun y => -G y) y u w z = -(fderiv ℝ G y u w z) := by
  rw [fd_neg_eq G y]
  first
    | rfl
    | simp

lemma christ_neg (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV)
    (h : HopfIsChristoffel G Γ U) : HopfIsChristoffel (fun y => -G y) Γ U := by
  unfold HopfIsChristoffel at h ⊢
  intro y hy u w z
  have e := h y hy u w z
  have h0 : (fun y => -G y) y (Γ y u w) z = -(G y (Γ y u w) z) := rfl
  rw [h0, fd_neg_apply G y u w z, fd_neg_apply G y w u z, fd_neg_apply G y z u w]
  linarith [e]

lemma coord_symm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (hsym : ∀ x u v, g x u v = g x v u) (p : HopfM) (y a b : HopfV) :
    hopfCoordMetric g p y a b = hopfCoordMetric g p y b a := by
  simp only [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]
  exact hsym _ _ _

lemma coord_nonpos (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (hneg : ∀ x u, u ≠ 0 → g x u u < 0) (p : HopfM) (y w : HopfV) :
    hopfCoordMetric g p y w w ≤ 0 := by
  have key : ∀ (x : HopfM) (z : HopfV), g x z z ≤ 0 := by
    intro x z
    by_cases hz : z = 0
    · subst hz
      simp
    · exact (hneg x z hz).le
  simp only [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]
  exact key _ _

lemma cs_nonpos (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a)
    (hB : ∀ w, B w w ≤ 0) (u v : HopfV) : B u v ^ 2 ≤ B u u * B v v := by
  have key : ∀ x : ℝ, 0 ≤ (-B v v) * (x * x) + (-2 * B u v) * x + (-B u u) := by
    intro x
    have h := hB (u + x • v)
    have e : B (u + x • v) (u + x • v)
        = B u u + x * B u v + x * B v u + x * x * B v v := by
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e, hsym v u] at h
    linarith
  have hd : discrim (-B v v) (-2 * B u v) (-B u u) ≤ 0 :=
    discrim_le_zero (fun x => by have := key x; linarith)
  simp only [discrim] at hd
  nlinarith [hd]

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  rintro ⟨g, hg, hK⟩
  unfold HopfIsNegMetric at hg
  obtain ⟨hsym, hneg, hsm⟩ := hg
  unfold Hypothesis at hH
  apply hH
  refine ⟨fun x => -g x, ?_, ?_⟩
  · unfold HopfIsSmoothMetric
    refine ⟨?_, ?_, ?_⟩
    · intro x u v
      simp only [ContinuousLinearMap.neg_apply]
      rw [hsym x u v]
    · intro x u hu
      have := hneg x u hu
      simp only [ContinuousLinearMap.neg_apply]
      linarith
    · intro p
      rw [coord_neg_fun g p]
      exact (hsm p).neg
  · unfold HopfPositiveSectional
    intro p
    obtain ⟨Γ, hΓ, hC, hk⟩ := hK p
    refine ⟨Γ, hΓ, ?_, ?_⟩
    · rw [coord_neg_fun g p]
      exact christ_neg _ Γ _ hC
    · intro u v huv
      have h1 : hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u /
          (hopfCoordMetric g p (extChartAt HopfI p p) u u *
              hopfCoordMetric g p (extChartAt HopfI p p) v v -
            hopfCoordMetric g p (extChartAt HopfI p p) u v ^ 2) < 0 := hk u v huv
      have hD : 0 ≤ hopfCoordMetric g p (extChartAt HopfI p p) u u *
              hopfCoordMetric g p (extChartAt HopfI p p) v v -
            hopfCoordMetric g p (extChartAt HopfI p p) u v ^ 2 := by
        have := cs_nonpos (hopfCoordMetric g p (extChartAt HopfI p p))
          (coord_symm g hsym p (extChartAt HopfI p p))
          (coord_nonpos g hneg p (extChartAt HopfI p p)) u v
        linarith
      have hN : hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0 := by
        by_contra hc
        have hc' := not_lt.mp hc
        have := div_nonneg hc' hD
        linarith
      rw [coord_neg g p]
      simp only [ContinuousLinearMap.neg_apply]
      linarith
