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

/-- Gram determinant `B(u,u)B(v,v) - B(u,v)^2` of a bilinear form. -/
def hopfGram (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  B u u * B v v - B u v * B u v

/-- `g` is a smooth, symmetric, pointwise negative-definite field of bilinear forms. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The normalized sectional curvature `⟨R(u,v)v,u⟩ / Gram(u,v)` of `g` is strictly
negative on every plane at every point. -/
def HopfNegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u / hopfGram (g p) u v < 0

def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧ HopfNegSectional g

-- @@ Proof
open Metric

lemma coord_neg (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) :
    hopfCoordMetric (fun x => -g x) p = fun y => -hopfCoordMetric g p y := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp [hopfCoordMetric]

lemma fderiv_neg_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) :
    fderiv ℝ (fun y => -f y) x v = -(fderiv ℝ f x v) := by
  first
  | (rw [fderiv_neg]; rfl)
  | simp [fderiv_neg]

lemma christ_neg (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV)
    (h : HopfIsChristoffel G Γ U) : HopfIsChristoffel (fun y => -G y) Γ U := by
  intro y hy u w z
  have h0 := h y hy u w z
  have e1 : ∀ a b c : HopfV,
      fderiv ℝ (fun y => -G y) y a b c = -(fderiv ℝ G y a b c) := by
    intro a b c
    rw [fderiv_neg_apply' G y a]
    first
    | rfl
    | simp
  have e2 : (fun y => -G y) y (Γ y u w) z = -(G y (Γ y u w) z) := rfl
  have e3 : (-G y) (Γ y u w) z = -(G y (Γ y u w) z) := rfl
  rw [e1, e1, e1]
  first
  | linarith [e2, e3]
  | (rw [e2]; linarith)
  | (show -(G y (Γ y u w) z) = _
     linarith)
  | (simp only [neg_apply] at *
     linarith)

lemma expand_sq (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (u v : HopfV) (t : ℝ) :
    B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
  have h1 : B (u + t • v) (u + t • v) = B u u + t * B u v + t * B v u + t * t * B v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h1, hs v u]
  ring

lemma gram_pos (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (u v : HopfV)
    (hli : LinearIndependent ℝ ![u, v]) : 0 < hopfGram B u v := by
  have hpair := LinearIndependent.pair_iff.1 hli
  have hv : v ≠ 0 := by
    intro hv0
    have := hpair 0 1 (by simp [hv0])
    exact one_ne_zero this.2
  have ha : 0 < B v v := hp v hv
  have ha' : B v v ≠ 0 := ha.ne'
  have key : ∀ t : ℝ, 0 < B u u + 2 * t * B u v + t ^ 2 * B v v := by
    intro t
    have hne : u + t • v ≠ 0 := by
      intro h0
      have := hpair 1 t (by rw [one_smul]; exact h0)
      exact one_ne_zero this.1
    rw [← expand_sq B hs u v t]
    exact hp _ hne
  have ht : (-B u v / B v v) * B v v = -B u v := by
    field_simp
  have hk := mul_pos (key (-B u v / B v v)) ha
  have e : (B u u + 2 * (-B u v / B v v) * B u v + (-B u v / B v v) ^ 2 * B v v) * B v v
      = B u u * B v v - B u v * B u v := by
    linear_combination ((-B u v / B v v) * B v v + B u v) * ht
  unfold hopfGram
  linarith

lemma gram_neg (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hn : ∀ u, u ≠ 0 → B u u < 0) (u v : HopfV)
    (hli : LinearIndependent ℝ ![u, v]) : 0 < hopfGram B u v := by
  have h := gram_pos (-B)
    (fun a b => by simp only [neg_apply]; rw [hs])
    (fun a ha => by simp only [neg_apply]; linarith [hn a ha]) u v hli
  have e : hopfGram (-B) u v = hopfGram B u v := by
    simp only [hopfGram, neg_apply]; ring
  rwa [e] at h

theorem main : Hypothesis → Result := by
  intro hH ⟨g, ⟨hs, hn, hsm⟩, hK⟩
  apply hH
  refine ⟨fun x => -g x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    simp only [neg_apply]
    rw [hs]
  · intro x u hu
    simp only [neg_apply]
    linarith [hn x u hu]
  · intro p
    rw [coord_neg]
    exact (hsm p).neg
  · intro p
    obtain ⟨Γ, hΓ, hC, hneg⟩ := hK p
    refine ⟨Γ, hΓ, ?_, ?_⟩
    · rw [coord_neg]
      exact christ_neg _ Γ _ hC
    · intro u v hli
      rw [coord_neg]
      have hg := gram_neg (g p) (hs p) (hn p) u v hli
      have h1 := hneg u v hli
      have h2 : hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0 := by
        by_contra hc
        have hc' : 0 ≤ hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u := le_of_not_gt hc
        have := div_nonneg hc' hg.le
        linarith
      simp only [neg_apply]
      linarith
