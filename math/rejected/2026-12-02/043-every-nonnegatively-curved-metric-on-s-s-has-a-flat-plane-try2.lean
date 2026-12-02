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
/-- `Γ p` is a smooth Levi-Civita connection (Christoffel symbols) for `g` in the chart at
every point `p`. -/
def HopfLeviCivitaAtlas (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target

/-- All sectional curvatures are nonnegative at every point. -/
def HopfNonnegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM, ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
    0 ≤ hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u

/-- Every smooth nonnegatively curved metric on `S² × S²` has a flat plane somewhere. -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV),
    HopfIsSmoothMetric g → HopfLeviCivitaAtlas g Γ → HopfNonnegSectional g Γ →
    ∃ p : HopfM, ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧
      hopfCoordMetric g p (extChartAt HopfI p p)
        (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u = 0

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro g Γ hg hΓ hnn
  unfold HopfLeviCivitaAtlas at hΓ
  unfold HopfNonnegSectional at hnn
  by_contra hno
  apply hH
  refine ⟨g, hg, ?_⟩
  unfold HopfPositiveSectional
  intro p
  refine ⟨Γ p, (hΓ p).1, (hΓ p).2, ?_⟩
  intro u v huv
  rcases (hnn p u v huv).lt_or_eq with h | h
  · exact h
  · exact absurd ⟨p, u, v, huv, h.symm⟩ hno

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  rintro ⟨g, hg, hpos⟩
  unfold HopfPositiveSectional at hpos
  choose Γ hΓs hΓc hΓpos using hpos
  have hA : HopfLeviCivitaAtlas g Γ := by
    unfold HopfLeviCivitaAtlas
    intro p
    exact ⟨hΓs p, hΓc p⟩
  have hN : HopfNonnegSectional g Γ := by
    unfold HopfNonnegSectional
    intro p u v huv
    exact (hΓpos p u v huv).le
  obtain ⟨p, u, v, huv, h0⟩ := hR g Γ hg hA hN
  have hlt := hΓpos p u v huv
  exact hlt.ne' h0
