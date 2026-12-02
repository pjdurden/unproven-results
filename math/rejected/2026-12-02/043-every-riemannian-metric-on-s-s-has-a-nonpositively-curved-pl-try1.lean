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

/-- Every smooth Riemannian metric on `S² × S²` (with its Levi-Civita connection) has a point
and two `g`-unit, linearly independent tangent vectors spanning a plane of nonpositive
curvature. -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV),
    HopfIsSmoothMetric g → HopfLeviCivitaAtlas g Γ →
    ∃ p : HopfM, ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧
      hopfCoordMetric g p (extChartAt HopfI p p) u u = 1 ∧
      hopfCoordMetric g p (extChartAt HopfI p p) v v = 1 ∧
      hopfCoordMetric g p (extChartAt HopfI p p)
        (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u ≤ 0

-- @@ Proof
lemma chart_comp_symm_fderiv (p : HopfM) :
    fderiv ℝ ((extChartAt HopfI p) ∘ (extChartAt HopfI p).symm) (extChartAt HopfI p p)
      = ContinuousLinearMap.id ℝ HopfV := by
  have h : ((extChartAt HopfI p) ∘ (extChartAt HopfI p).symm)
      =ᶠ[nhds (extChartAt HopfI p p)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := HopfI) p] with y hy
    exact (extChartAt HopfI p).right_inv hy
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h]
  exact fderiv_id

lemma coordMetric_center (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM)
    (u w : HopfV) :
    hopfCoordMetric g p (extChartAt HopfI p p) u w = g p u w := by
  simp only [hopfCoordMetric, extChartAt_to_inv, chart_comp_symm_fderiv,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply]

lemma curv_smul_left (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v w : HopfV)
    (a : ℝ) :
    hopfCoordCurv Γ y (a • u) v w = a • hopfCoordCurv Γ y u v w := by
  simp only [hopfCoordCurv, map_smul, ContinuousLinearMap.smul_apply, smul_sub, smul_add]

lemma curv_smul_right (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV)
    (b : ℝ) :
    hopfCoordCurv Γ y u (b • v) (b • v) = (b * b) • hopfCoordCurv Γ y u v v := by
  simp only [hopfCoordCurv, map_smul, ContinuousLinearMap.smul_apply, smul_sub, smul_add,
    smul_smul]

lemma inv_sqrt_mul (c : ℝ) (hc : 0 < c) :
    (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * c) = 1 := by
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']

lemma normalize_aux (G : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (hG : ∀ u, u ≠ 0 → 0 < G u u)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v : HopfV)
    (huv : LinearIndependent ℝ ![u, v])
    (hle : G (hopfCoordCurv Γ y u v v) u ≤ 0) :
    ∃ u' v' : HopfV, LinearIndependent ℝ ![u', v'] ∧ G u' u' = 1 ∧ G v' v' = 1 ∧
      G (hopfCoordCurv Γ y u' v' v') u' ≤ 0 := by
  have hpair := LinearIndependent.pair_iff.mp huv
  have hu : u ≠ 0 := by
    intro h0
    exact one_ne_zero (hpair 1 0 (by simp [h0])).1
  have hv : v ≠ 0 := by
    intro h0
    exact one_ne_zero (hpair 0 1 (by simp [h0])).2
  have hcu := hG u hu
  have hcv := hG v hv
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (Real.sqrt (G u u))⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = (Real.sqrt (G v v))⁻¹ := ⟨_, rfl⟩
  have ha : a ≠ 0 := by
    rw [ha_def]; exact inv_ne_zero (Real.sqrt_pos.mpr hcu).ne'
  have hb : b ≠ 0 := by
    rw [hb_def]; exact inv_ne_zero (Real.sqrt_pos.mpr hcv).ne'
  have haa : a * (a * G u u) = 1 := by
    rw [ha_def]; exact inv_sqrt_mul _ hcu
  have hbb : b * (b * G v v) = 1 := by
    rw [hb_def]; exact inv_sqrt_mul _ hcv
  refine ⟨a • u, b • v, ?_, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := hpair (s * a) (t * b) (by rw [mul_smul, mul_smul]; exact hst)
    exact ⟨(mul_eq_zero.mp h.1).resolve_right ha, (mul_eq_zero.mp h.2).resolve_right hb⟩
  · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact haa
  · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact hbb
  · rw [curv_smul_left, curv_smul_right]
    have e : G (a • ((b * b) • hopfCoordCurv Γ y u v v)) (a • u)
        = (a * a * (b * b)) * G (hopfCoordCurv Γ y u v v) u := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have h0 : 0 ≤ a * a * (b * b) := mul_nonneg (mul_self_nonneg a) (mul_self_nonneg b)
    nlinarith [h0, hle]

theorem main : Hypothesis → Result := by
  intro hH g Γ hg hΓ
  by_contra hR
  obtain ⟨hsymm, hpd, hsmooth⟩ := hg
  have hpos : HopfPositiveSectional g := by
    intro p
    refine ⟨Γ p, (hΓ p).1, (hΓ p).2, fun u v huv => ?_⟩
    by_contra hle
    push_neg at hle
    apply hR
    refine ⟨p, normalize_aux (hopfCoordMetric g p (extChartAt HopfI p p)) ?_ (Γ p)
      (extChartAt HopfI p p) u v huv hle⟩
    intro w hw
    rw [coordMetric_center]
    exact hpd p w hw
  exact hH ⟨g, ⟨hsymm, hpd, hsmooth⟩, hpos⟩

theorem reverse : Result → Hypothesis := by
  rintro hR ⟨g, hg, hpos⟩
  unfold HopfPositiveSectional at hpos
  choose Γ hΓs hΓc hΓpos using hpos
  obtain ⟨p, u, v, huv, -, -, hle⟩ := hR g Γ hg (fun p => ⟨hΓs p, hΓc p⟩)
  exact absurd (hΓpos p u v huv) (not_lt.mpr hle)
