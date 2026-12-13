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

/-- The Gram determinant `B(u,u) B(v,v) - B(u,v)^2` of two vectors for a bilinear form `B`. -/
def hopfGram (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  B u u * B v v - B u v * B u v

/-- The normalized sectional curvature `⟨R(u,v)v,u⟩ / (|u|^2 |v|^2 - ⟨u,v⟩^2)` at `p`,
computed in the chart at `p` with Christoffel field `Γ`. -/
def hopfSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p)
      (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u /
    hopfGram (hopfCoordMetric g p (extChartAt HopfI p p)) u v

/-- Every smooth Riemannian metric on `S² × S²` has a point where, for every smooth
Levi-Civita Christoffel field, some 2-plane has nonpositive normalized sectional curvature. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∃ p : HopfM, ∀ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target →
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target →
      ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧ hopfSectional g p Γ u v ≤ 0

-- @@ Proof
open Metric

lemma coord_nonneg {g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ} (hg : HopfIsSmoothMetric g)
    (p : HopfM) (y : HopfV) : ∀ u, 0 ≤ hopfCoordMetric g p y u u := by
  have hnn : ∀ x w, 0 ≤ g x w w := by
    intro x w
    by_cases h : w = 0
    · subst h; simp
    · exact (hg.2.1 x w h).le
  intro u
  simp only [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]
  exact hnn _ _

lemma coord_symm {g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ} (hg : HopfIsSmoothMetric g)
    (p : HopfM) (y : HopfV) : ∀ u v, hopfCoordMetric g p y u v = hopfCoordMetric g p y v u := by
  intro u v
  simp only [hopfCoordMetric, ContinuousLinearMap.bilinearComp_apply]
  exact hg.1 _ _ _

lemma gram_nonneg (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hn : ∀ u, 0 ≤ B u u) (u v : HopfV) : 0 ≤ hopfGram B u v := by
  have key : ∀ t : ℝ, 0 ≤ B v v * t * t + (2 * B u v) * t + B u u := by
    intro t
    have h := hn (u + t • v)
    have e : B v u = B u v := hs v u
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at h
    rw [e] at h
    nlinarith [h]
  have hd := discrim_le_zero (a := B v v) (b := 2 * B u v) (c := B u u)
    (fun t => by nlinarith [key t])
  unfold discrim at hd
  unfold hopfGram
  nlinarith [hd]

theorem main : Hypothesis → Result := by
  intro hH g hg
  by_contra hcon
  push_neg at hcon
  apply hH
  refine ⟨g, hg, fun p => ?_⟩
  obtain ⟨Γ, hΓs, hΓc, hK⟩ := hcon p
  refine ⟨Γ, hΓs, hΓc, fun u v huv => ?_⟩
  have hK' := hK u v huv
  unfold hopfSectional at hK'
  have hG : 0 ≤ hopfGram (hopfCoordMetric g p (extChartAt HopfI p p)) u v :=
    gram_nonneg _ (coord_symm hg p _) (coord_nonneg hg p _) u v
  rcases hG.lt_or_eq with hG | hG
  · first
      | exact (div_pos_iff_of_pos_right hG).mp hK'
      | exact (div_pos_iff.mp hK').elim (fun h => h.1)
          (fun h => absurd h.2 (not_lt.mpr hG.le))
  · rw [← hG, div_zero] at hK'
    exact absurd hK' (lt_irrefl 0)
