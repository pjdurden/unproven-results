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
/-- For every convex body `K`, every radius `r > 0` and every set `C` of centers
pairwise at distance at least `2r`, the union of the closed `r`-balls around `C`
has upper density at most the maximal packing density of `K`. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ∀ r : ℝ, 0 < r → ∀ C : Set E3,
    C.Pairwise (fun c d => 2 * r ≤ dist c d) →
    upperDensity (⋃ c ∈ C, Metric.closedBall c r) ≤ packingDensity K

-- @@ Proof
open scoped Pointwise

set_option maxHeartbeats 800000

lemma det_refl_E3 :
    LinearMap.det ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 := by
  have h : ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = LinearMap.id :=
    LinearMap.ext fun _ => rfl
  rw [h, LinearMap.det_id]

lemma rigidCopy_refl_ball (c : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) c
      = Metric.closedBall c 1 := by
  ext x
  simp only [rigidCopy, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [dist_eq_norm] using hy
  · intro hx
    exact ⟨x - c, by simpa [dist_eq_norm] using hx, by simp⟩

lemma isPacking_of_sep (C : Set E3) (hC : C.Pairwise fun c d => 2 ≤ dist c d) :
    IsPacking (Metric.closedBall (0 : E3) 1)
      ((fun c => (LinearIsometryEquiv.refl ℝ E3, c)) '' C) := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨c, -, rfl⟩
    exact det_refl_E3
  · rintro p ⟨c, hc, rfl⟩ q ⟨d, hd, rfl⟩ hpq
    have hcd : c ≠ d := fun h => hpq (by rw [h])
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) c))
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) d))
    rw [rigidCopy_refl_ball, rigidCopy_refl_ball, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    have h2 := hC hc hd hcd
    exact Metric.ball_disjoint_ball (by linarith)

lemma union_eq (C : Set E3) :
    (⋃ p ∈ (fun c => (LinearIsometryEquiv.refl ℝ E3, c)) '' C,
        rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
      = ⋃ c ∈ C, Metric.closedBall c 1 := by
  rw [Set.biUnion_image]
  exact Set.iUnion₂_congr fun c _ => rigidCopy_refl_ball c

lemma ball_union_le (C : Set E3) (hC : C.Pairwise fun c d => 2 ≤ dist c d) :
    upperDensity (⋃ c ∈ C, Metric.closedBall c 1)
      ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
  rw [← union_eq C]
  unfold packingDensity
  exact le_iSup₂ (f := fun (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3))
      (_ : IsPacking (Metric.closedBall (0 : E3) 1) P) =>
      upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2))
    _ (isPacking_of_sep C hC)

lemma upperDensity_smul_le (U : Set E3) {r : ℝ} (hr : 0 < r) :
    upperDensity (r • U) ≤ upperDensity U := by
  have hr0 : r ≠ 0 := hr.ne'
  have key : ∀ R : ℝ,
      MeasureTheory.volume (r • U ∩ Metric.ball (0 : E3) R)
          / MeasureTheory.volume (Metric.ball (0 : E3) R)
        = MeasureTheory.volume (U ∩ Metric.ball (0 : E3) (R * r⁻¹))
          / MeasureTheory.volume (Metric.ball (0 : E3) (R * r⁻¹)) := by
    intro R
    have hb : Metric.ball (0 : E3) R = r • Metric.ball (0 : E3) (R * r⁻¹) := by
      rw [smul_ball hr0, smul_zero, Real.norm_eq_abs, abs_of_pos hr]
      congr 1
      rw [mul_comm R, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    rw [hb, ← Set.smul_set_inter₀ hr0, MeasureTheory.Measure.addHaar_smul,
      MeasureTheory.Measure.addHaar_smul]
    exact ENNReal.mul_div_mul_left _ _
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hr0))).ne' ENNReal.ofReal_ne_top
  have hmap : Filter.Tendsto (fun R : ℝ => R * r⁻¹) Filter.atTop Filter.atTop := by
    first
    | exact Filter.tendsto_id.atTop_mul_const (inv_pos.mpr hr)
    | exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hr) Filter.tendsto_id
    | exact Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b * r, fun a ha => by rw [le_mul_inv_iff₀ hr]; exact ha⟩
  have h1 : upperDensity (r • U) = Filter.limsup
      ((fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R)
          / MeasureTheory.volume (Metric.ball (0 : E3) R)) ∘ (fun R : ℝ => R * r⁻¹))
      Filter.atTop := by
    unfold upperDensity
    exact congrArg (fun f => Filter.limsup f Filter.atTop) (funext key)
  have h2 : Filter.limsup
      ((fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R)
          / MeasureTheory.volume (Metric.ball (0 : E3) R)) ∘ (fun R : ℝ => R * r⁻¹))
      Filter.atTop
      = Filter.limsup
      (fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R)
          / MeasureTheory.volume (Metric.ball (0 : E3) R))
      (Filter.map (fun R : ℝ => R * r⁻¹) Filter.atTop) := by
    first
    | rfl
    | exact Filter.limsup_comp _ _ _
  rw [h1, h2]
  unfold upperDensity
  first
  | exact Filter.limsup_le_limsup_of_le hmap
  | exact sInf_le_sInf fun a ha => hmap ha

lemma union_scale (C : Set E3) {r : ℝ} (hr : 0 < r) :
    (⋃ c ∈ C, Metric.closedBall c r)
      = r • ⋃ d ∈ (fun c : E3 => r⁻¹ • c) '' C, Metric.closedBall d 1 := by
  have hr0 : r ≠ 0 := hr.ne'
  rw [Set.biUnion_image]
  ext x
  rw [Set.mem_smul_set]
  simp only [Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨c, hc, hxc⟩
    refine ⟨r⁻¹ • x, ⟨c, hc, ?_⟩, smul_inv_smul₀ hr0 x⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * dist x c ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hxc (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr0
  · rintro ⟨y, ⟨c, hc, hyc⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    have h : dist (r • y) c = r * dist y (r⁻¹ • c) := by
      conv_lhs => rw [← smul_inv_smul₀ hr0 c]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    rw [h]
    calc r * dist y (r⁻¹ • c) ≤ r * 1 := mul_le_mul_of_nonneg_left hyc hr.le
      _ = r := mul_one r

theorem main : Hypothesis → Result := by
  intro hH K hK r hr C hC
  have hr0 : r ≠ 0 := hr.ne'
  have hC' : ((fun c : E3 => r⁻¹ • c) '' C).Pairwise (fun c d => 2 ≤ dist c d) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    have hcd : c ≠ d := fun h => hne (by rw [h])
    have h2 : 2 * r ≤ dist c d := hC hc hd hcd
    show 2 ≤ dist (r⁻¹ • c) (r⁻¹ • d)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc (2 : ℝ) = r⁻¹ * (2 * r) := by
          rw [mul_comm 2 r, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
      _ ≤ r⁻¹ * dist c d := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hr.le)
  calc upperDensity (⋃ c ∈ C, Metric.closedBall c r)
      = upperDensity (r • ⋃ d ∈ (fun c : E3 => r⁻¹ • c) '' C, Metric.closedBall d 1) := by
        rw [union_scale C hr]
    _ ≤ upperDensity (⋃ d ∈ (fun c : E3 => r⁻¹ • c) '' C, Metric.closedBall d 1) :=
        upperDensity_smul_le _ hr
    _ ≤ packingDensity (Metric.closedBall (0 : E3) 1) := ball_union_le _ hC'
    _ ≤ packingDensity K := hH K hK
