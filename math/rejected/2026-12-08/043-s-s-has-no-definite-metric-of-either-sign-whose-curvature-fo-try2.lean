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
/-- `g` is a smooth field of symmetric forms on `S² × S²` that is definite of sign `ε = ±1`. -/
def HopfIsDefiniteMetric (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → 0 < ε * g x u u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The curvature form `⟨R(u,v)v,u⟩` has the sign `ε` on every independent pair, everywhere. -/
def HopfSignedSectional (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < ε * hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- No definite metric (positive or negative) on `S² × S²` has curvature of its own sign. -/
def Result : Prop :=
  ¬ ∃ (ε : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ),
    HopfIsDefiniteMetric ε g ∧ HopfSignedSectional ε g

-- @@ Proof
abbrev HopfBil := HopfV →L[ℝ] HopfV →L[ℝ] ℝ

lemma coord_neg (g : HopfM → HopfBil) (p : HopfM) :
    hopfCoordMetric (fun x => -g x) p = fun y => -hopfCoordMetric g p y := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rfl

lemma fderiv_neg_apply3 (G : HopfV → HopfBil) (y u w z : HopfV) :
    fderiv ℝ (fun y => -G y) y u w z = -(fderiv ℝ G y u w z) := by
  have key : ∀ e : HopfBil ≃L[ℝ] HopfBil, (∀ b, e b = -b) →
      fderiv ℝ (fun y => -G y) y u w z = -(fderiv ℝ G y u w z) := by
    intro e he
    have h : (fun y => -G y) = ⇑e ∘ G := by
      funext y
      show -G y = e (G y)
      rw [he]
    rw [h, ContinuousLinearEquiv.comp_fderiv]
    show e (fderiv ℝ G y u) w z = _
    rw [he]
    first
    | rfl
    | simp [ContinuousLinearMap.neg_apply]
  first
  | exact key (ContinuousLinearEquiv.neg ℝ (M := HopfBil)) (fun _ => rfl)
  | exact key (ContinuousLinearEquiv.equivOfInverse (-ContinuousLinearMap.id ℝ HopfBil)
      (-ContinuousLinearMap.id ℝ HopfBil) (fun x => by simp) (fun x => by simp))
      (fun _ => rfl)

theorem main : Hypothesis → Result := by
  rintro hH ⟨ε, g, ⟨hε, hsym, hdef, hsm⟩, hsec⟩
  rcases hε with rfl | rfl
  · apply hH
    refine ⟨g, ⟨hsym, fun x u hu => by have := hdef x u hu; linarith, hsm⟩, ?_⟩
    intro p
    obtain ⟨Γ, hΓ, hK, hpos⟩ := hsec p
    exact ⟨Γ, hΓ, hK, fun u v huv => by have := hpos u v huv; linarith⟩
  · apply hH
    refine ⟨fun x => -g x, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x u v
      show -(g x u v) = -(g x v u)
      rw [hsym x u v]
    · intro x u hu
      show 0 < -(g x u u)
      have := hdef x u hu
      linarith
    · intro p
      rw [coord_neg]
      exact (hsm p).neg
    · intro p
      obtain ⟨Γ, hΓ, hK, hpos⟩ := hsec p
      refine ⟨Γ, hΓ, ?_, ?_⟩
      · unfold HopfIsChristoffel at hK ⊢
        intro y hy u w z
        rw [coord_neg]
        simp only [fderiv_neg_apply3, ContinuousLinearMap.neg_apply]
        have := hK y hy u w z
        linarith
      · intro u v huv
        have := hpos u v huv
        rw [coord_neg]
        simp only [ContinuousLinearMap.neg_apply]
        linarith

theorem reverse : Result → Hypothesis := by
  rintro hR ⟨g, ⟨hsym, hpos, hsm⟩, hsec⟩
  apply hR
  refine ⟨1, g, ⟨Or.inl rfl, hsym, fun x u hu => by have := hpos x u hu; linarith, hsm⟩, ?_⟩
  intro p
  obtain ⟨Γ, hΓ, hK, hp⟩ := hsec p
  exact ⟨Γ, hΓ, hK, fun u v huv => by have := hp u v huv; linarith⟩
