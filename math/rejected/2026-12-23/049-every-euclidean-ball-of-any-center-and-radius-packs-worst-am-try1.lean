-- @@ Hyp
/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E3) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- The image of `K` under the rigid motion `x ↦ A x + v`. -/
def rigidCopy (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : Set E3 :=
  (fun x => A x + v) '' K

/-- A packing of `K`: a set of rigid motions (orientation-preserving isometries
plus translations) whose images of `K` have pairwise disjoint interiors. -/
def IsPacking (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) : Prop :=
  (∀ p ∈ P, LinearMap.det (p.1.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) ∧
  P.Pairwise (fun p q =>
    Disjoint (interior (rigidCopy K p.1 p.2)) (interior (rigidCopy K q.1 q.2)))

/-- Upper density of a set: the limsup, as `R → ∞`, of the fraction of the ball
of radius `R` around the origin that the set covers. -/
def upperDensity (U : Set E3) : ENNReal :=
  Filter.limsup
    (fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R) /
      MeasureTheory.volume (Metric.ball (0 : E3) R))
    Filter.atTop

/-- The maximal packing density of `K`: the supremum of the upper densities of
all packings by congruent copies of `K`. -/
def packingDensity (K : Set E3) : ENNReal :=
  ⨆ (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K P),
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)

/-- Ulam's packing conjecture: no convex body in ℝ³ has a smaller maximal
packing density than the ball. -/
def Hypothesis : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity K

-- @@ Stmt
/-- Ulam's packing conjecture, lifted to every ball: the minimum of the maximal packing
density over convex bodies is attained, and every Euclidean ball (any center, any
radius) attains it. -/
def Result : Prop :=
  (∃ K₀ : Set E3, IsConvexBody K₀ ∧
      ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K) ∧
  ∀ (c : E3) (r : ℝ), 0 < r → ∀ K : Set E3, IsConvexBody K →
    packingDensity (Metric.closedBall c r) ≤ packingDensity K

-- @@ Proof
open scoped Pointwise

theorem w_pd_le_of {K L : Set E3}
    (h : ∀ P, IsPacking K P → ∃ Q, IsPacking L Q ∧
      upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2) ≤
        upperDensity (⋃ q ∈ Q, rigidCopy L q.1 q.2)) :
    packingDensity K ≤ packingDensity L := by
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  obtain ⟨Q, hQ, hle⟩ := h P hP
  exact le_iSup₂_of_le Q hQ hle

theorem w_norm_smul_lt {r : ℝ} (hr : 0 < r) (x : E3) (R : ℝ) :
    ‖r • x‖ < R ↔ ‖x‖ < R / r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, lt_div_iff₀ hr, mul_comm]

theorem w_smul_inter_ball (U : Set E3) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (r • U) ∩ Metric.ball (0 : E3) R = r • (U ∩ Metric.ball (0 : E3) (R / r)) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_smul_set, mem_ball_zero_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (w_norm_smul_lt hr x R).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (w_norm_smul_lt hr x R).2 hxR⟩

theorem w_ball_eq_smul {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Metric.ball (0 : E3) R = r • Metric.ball (0 : E3) (R / r) := by
  ext y
  simp only [Set.mem_smul_set, mem_ball_zero_iff]
  constructor
  · intro hy
    refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
    exact (w_norm_smul_lt hr _ R).1 (by rwa [smul_inv_smul₀ hr.ne'])
  · rintro ⟨x, hx, rfl⟩
    exact (w_norm_smul_lt hr x R).2 hx

theorem w_ratio_smul (U : Set E3) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    MeasureTheory.volume ((r • U) ∩ Metric.ball (0 : E3) R) /
        MeasureTheory.volume (Metric.ball (0 : E3) R)
      = MeasureTheory.volume (U ∩ Metric.ball (0 : E3) (R / r)) /
        MeasureTheory.volume (Metric.ball (0 : E3) (R / r)) := by
  rw [w_smul_inter_ball U hr R, w_ball_eq_smul hr R, MeasureTheory.Measure.addHaar_smul,
    MeasureTheory.Measure.addHaar_smul]
  exact ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hr.ne'))).ne' ENNReal.ofReal_ne_top

def wRatio (U : Set E3) (R : ℝ) : ENNReal :=
  MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R) /
    MeasureTheory.volume (Metric.ball (0 : E3) R)

theorem w_upperDensity_smul_le (U : Set E3) {r : ℝ} (hr : 0 < r) :
    upperDensity ((fun y : E3 => r • y) '' U) ≤ upperDensity U := by
  have ht : Filter.Tendsto (fun R : ℝ => R / r) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const hr
  have hfun : wRatio (r • U) = wRatio U ∘ (fun R : ℝ => R / r) :=
    funext fun R => w_ratio_smul U hr R
  show Filter.limsup (wRatio (r • U)) Filter.atTop ≤ Filter.limsup (wRatio U) Filter.atTop
  rw [hfun]
  exact Filter.limsup_le_limsup_of_le (u := wRatio U) ht

theorem w_pd_le_of_scaled {K K' : Set E3} {r : ℝ} (hr : 0 < r)
    (Φ : (E3 ≃ₗᵢ[ℝ] E3) × E3 → (E3 ≃ₗᵢ[ℝ] E3) × E3)
    (hΦ : ∀ p, (Φ p).1 = p.1)
    (key : ∀ p : (E3 ≃ₗᵢ[ℝ] E3) × E3,
      rigidCopy K' p.1 p.2 = (fun y : E3 => r • y) '' rigidCopy K (Φ p).1 (Φ p).2) :
    packingDensity K' ≤ packingDensity K := by
  apply w_pd_le_of
  intro P hP
  obtain ⟨hdet, hpw⟩ := hP
  refine ⟨Φ '' P, And.intro ?_ ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hΦ p]
    exact hdet p hp
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (congrArg Φ h)
    have hd : Disjoint (interior (rigidCopy K' p.1 p.2)) (interior (rigidCopy K' q.1 q.2)) :=
      hpw hp hq hpq
    rw [key p, key q] at hd
    have ho : IsOpenMap (fun y : E3 => r • y) := isOpenMap_smul₀ hr.ne'
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    exact Set.disjoint_left.1 hd
      (ho.image_interior_subset (rigidCopy K (Φ p).1 (Φ p).2) ⟨x, hx1, rfl⟩)
      (ho.image_interior_subset (rigidCopy K (Φ q).1 (Φ q).2) ⟨x, hx2, rfl⟩)
  · have hU : (⋃ p ∈ P, rigidCopy K' p.1 p.2)
        = (fun y : E3 => r • y) '' (⋃ q ∈ Φ '' P, rigidCopy K q.1 q.2) := by
      rw [Set.biUnion_image, Set.image_iUnion₂]
      exact Set.iUnion₂_congr fun p _ => key p
    rw [hU]
    exact w_upperDensity_smul_le _ hr

theorem w_rigidCopy_sim (K : Set E3) {r : ℝ} (hr : 0 < r) (c : E3)
    (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy ((fun x => r • x + c) '' K) A v
      = (fun y : E3 => r • y) '' rigidCopy K A (r⁻¹ • (A c + v)) := by
  unfold rigidCopy
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x _
  show A (r • x + c) + v = r • (A x + r⁻¹ • (A c + v))
  rw [map_add, map_smul, smul_add, smul_inv_smul₀ hr.ne', add_assoc]

theorem w_pd_sim_le (K : Set E3) {r : ℝ} (hr : 0 < r) (c : E3) :
    packingDensity ((fun x => r • x + c) '' K) ≤ packingDensity K :=
  w_pd_le_of_scaled hr (fun p => (p.1, r⁻¹ • (p.1 c + p.2))) (fun _ => rfl)
    (fun p => w_rigidCopy_sim K hr c p.1 p.2)

theorem w_pd_sim_eq (K : Set E3) {r : ℝ} (hr : 0 < r) (c : E3) :
    packingDensity ((fun x => r • x + c) '' K) = packingDensity K := by
  refine le_antisymm (w_pd_sim_le K hr c) ?_
  have hinv : (fun x => r⁻¹ • x + (-(r⁻¹ • c))) '' ((fun x => r • x + c) '' K) = K := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id K]
    apply Set.image_congr
    intro x _
    show r⁻¹ • (r • x + c) + -(r⁻¹ • c) = x
    rw [smul_add, inv_smul_smul₀ hr.ne', add_neg_cancel_right]
  calc packingDensity K
      = packingDensity ((fun x => r⁻¹ • x + (-(r⁻¹ • c))) ''
          ((fun x => r • x + c) '' K)) := by rw [hinv]
    _ ≤ _ := w_pd_sim_le _ (inv_pos.mpr hr) _

theorem w_closedBall_eq_sim (c : E3) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall c r = (fun x => r • x + c) '' Metric.closedBall (0 : E3) 1 := by
  ext y
  simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc r⁻¹ * ‖y - c‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx hr.le
      _ = r := mul_one r

theorem w_unitBall_isConvexBody : IsConvexBody (Metric.closedBall (0 : E3) 1) :=
  ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩⟩

theorem main : Hypothesis → Result := by
  intro H
  refine ⟨⟨_, w_unitBall_isConvexBody, H⟩, fun c r hr K hK => ?_⟩
  rw [w_closedBall_eq_sim c hr, w_pd_sim_eq _ hr c]
  exact H K hK

theorem reverse : Result → Hypothesis := fun h K hK => h.2 0 1 one_pos K hK
