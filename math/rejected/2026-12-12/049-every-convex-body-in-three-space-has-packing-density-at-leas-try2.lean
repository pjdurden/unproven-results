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
/-- Every convex body in three-space admits packings by congruent copies
of upper density at least 1/125. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 125 : ENNReal) ≤ packingDensity K

-- @@ Proof
open MeasureTheory

def bv : Fin 3 → E3 := EuclideanSpace.basisFun (Fin 3) ℝ

lemma bv_on : Orthonormal ℝ bv := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal

def ctr (z : Fin 3 → ℤ) : E3 := ∑ i, (3 * (z i : ℝ)) • bv i

lemma ctr_sub (z w : Fin 3 → ℤ) :
    ctr z - ctr w = ∑ i, (3 * ((z i : ℝ) - w i)) • bv i := by
  unfold ctr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← sub_smul, ← mul_sub]

lemma norm_ctr_sub_ge (z w : Fin 3 → ℤ) (j : Fin 3) :
    |3 * ((z j : ℝ) - w j)| ≤ ‖ctr z - ctr w‖ := by
  have h1 := abs_real_inner_le_norm (bv j) (ctr z - ctr w)
  have h2 := bv_on.inner_right_fintype (fun i => 3 * ((z i : ℝ) - w i)) j
  try beta_reduce at h2
  rw [ctr_sub] at h1 ⊢
  rw [h2, bv_on.1 j, one_mul] at h1
  exact h1

lemma ctr_sep {z w : Fin 3 → ℤ} (h : z ≠ w) : 3 ≤ ‖ctr z - ctr w‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have h1 := norm_ctr_sub_ge z w j
  have h2 : (1:ℝ) ≤ |(z j : ℝ) - w j| := by
    have := Int.one_le_abs (sub_ne_zero.mpr hj)
    exact_mod_cast this
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h1
  linarith

lemma ball_disj {z w : Fin 3 → ℤ} (h : z ≠ w) :
    Disjoint (Metric.closedBall (ctr z) 1) (Metric.closedBall (ctr w) 1) := by
  apply Metric.closedBall_disjoint_closedBall
  rw [dist_eq_norm]
  have := ctr_sep h
  linarith

lemma norm_ctr_le (z : Fin 3 → ℤ) (m : ℕ) (hz : ∀ i, |(z i : ℝ)| ≤ (m : ℝ)) :
    ‖ctr z‖ ≤ 9 * m := by
  unfold ctr
  calc ‖∑ i, (3 * (z i : ℝ)) • bv i‖ ≤ ∑ i, ‖(3 * (z i : ℝ)) • bv i‖ := norm_sum_le _ _
    _ = ∑ i, 3 * |(z i : ℝ)| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_smul, bv_on.1 i, mul_one, Real.norm_eq_abs, abs_mul]
        norm_num
    _ ≤ ∑ _i : Fin 3, 3 * (m : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have := hz i
        linarith
    _ = 9 * m := by
        rw [Fin.sum_univ_three]
        ring

lemma rigidCopy_ball (v : E3) :
    rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) v
      = Metric.closedBall v 1 := by
  ext y
  simp only [rigidCopy, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using hx
  · intro h
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    refine ⟨y - v, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact h
    · simp

abbrev latP : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun z : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, ctr z))

abbrev latU : Set E3 :=
  ⋃ p ∈ latP, rigidCopy (Metric.closedBall (0:E3) 1) p.1 p.2

lemma latP_packing : IsPacking (Metric.closedBall (0:E3) 1) latP := by
  unfold IsPacking
  refine ⟨?_, ?_⟩
  · rintro p ⟨z, rfl⟩
    first
      | exact LinearMap.det_id
      | simp
  · rintro p ⟨z, rfl⟩ q ⟨w, rfl⟩ hpq
    have hzw : z ≠ w := by
      rintro rfl
      exact hpq rfl
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) (ctr z)))
      (interior (rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) (ctr w)))
    rw [rigidCopy_ball, rigidCopy_ball]
    exact Disjoint.mono interior_subset interior_subset (ball_disj hzw)

def shift (m : ℕ) (u : Fin 3 → Fin (2*m+1)) : Fin 3 → ℤ :=
  fun i => ((u i : ℕ) : ℤ) - m

lemma shift_bound (m : ℕ) (u : Fin 3 → Fin (2*m+1)) (i : Fin 3) :
    |((shift m u i : ℤ) : ℝ)| ≤ (m : ℝ) := by
  have h := (u i).isLt
  have h2 : |shift m u i| ≤ (m:ℤ) := by
    simp only [shift]
    rw [abs_le]
    constructor <;> omega
  exact_mod_cast h2

abbrev boxU (m : ℕ) : Set E3 :=
  ⋃ u ∈ (Finset.univ : Finset (Fin 3 → Fin (2*m+1))), Metric.closedBall (ctr (shift m u)) 1

lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  first
    | exact finrank_euclideanSpace_fin
    | simp

lemma vol_box (m : ℕ) :
    volume (boxU m) = (((2*m+1)^3 : ℕ) : ENNReal) * volume (Metric.closedBall (0:E3) 1) := by
  unfold boxU
  rw [measure_biUnion_finset]
  · have hv : ∀ u : Fin 3 → Fin (2*m+1),
        volume (Metric.closedBall (ctr (shift m u)) 1)
          = volume (Metric.closedBall (0:E3) 1) := by
      intro u
      first
        | rw [Measure.addHaar_closedBall' volume _ zero_le_one]
        | rw [Measure.addHaar_closedBall' _ zero_le_one]
      simp
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp
  · intro a _ b _ hab
    apply ball_disj
    intro h
    apply hab
    funext i
    apply Fin.ext
    have := congrFun h i
    simp only [shift] at this
    omega
  · intro u _
    exact measurableSet_closedBall

lemma box_subset (m : ℕ) :
    boxU m ⊆ latU ∩ Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ) := by
  intro y hy
  obtain ⟨u, -, hu⟩ := Set.mem_iUnion₂.mp hy
  refine Set.mem_inter ?_ ?_
  · refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_range.mpr ⟨shift m u, rfl⟩, ?_⟩
    show y ∈ rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3)
      (ctr (shift m u))
    rw [rigidCopy_ball]
    exact hu
  · rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 := norm_ctr_le (shift m u) m (shift_bound m u)
    have h2 := norm_add_le (y - ctr (shift m u)) (ctr (shift m u))
    rw [sub_add_cancel] at h2
    push_cast
    linarith

lemma scalar_ineq (m : ℕ) :
    (1/125 : ENNReal) * ENNReal.ofReal (((9*m+2 : ℕ) : ℝ) ^ 3)
      ≤ (((2*m+1)^3 : ℕ) : ENNReal) := by
  have hab : (9*m+2)^3 ≤ 125 * (2*m+1)^3 := by
    have h1 : 9*m+2 ≤ 5*(2*m+1) := by omega
    calc (9*m+2)^3 ≤ (5*(2*m+1))^3 := Nat.pow_le_pow_left h1 3
      _ = 125 * (2*m+1)^3 := by ring
  have e1 : ENNReal.ofReal (((9*m+2 : ℕ) : ℝ) ^ 3) = (((9*m+2)^3 : ℕ) : ENNReal) := by
    rw [← Nat.cast_pow]
    first
      | rw [ENNReal.ofReal_natCast]
      | simp
  rw [e1]
  have hc : (((9*m+2)^3 : ℕ) : ENNReal) ≤ (((125 * (2*m+1)^3) : ℕ) : ENNReal) := by
    exact_mod_cast hab
  calc (1/125 : ENNReal) * (((9*m+2)^3 : ℕ) : ENNReal)
      ≤ (1/125 : ENNReal) * (((125 * (2*m+1)^3) : ℕ) : ENNReal) := by
        first
          | exact mul_le_mul' le_rfl hc
          | gcongr
    _ = (((2*m+1)^3 : ℕ) : ENNReal) := by
        rw [Nat.cast_mul, ← mul_assoc]
        rw [show ((125 : ℕ) : ENNReal) = 125 by norm_num]
        rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma ratio_ge (m : ℕ) :
    (1/125 : ENNReal) ≤
      volume (latU ∩ Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ)) /
        volume (Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ)) := by
  have hR : (0:ℝ) < ((9*m+2 : ℕ) : ℝ) := by positivity
  have hb0 : volume (Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ)) ≠ 0 := by
    first
      | exact (Metric.measure_ball_pos volume (0:E3) hR).ne'
      | exact (Metric.measure_ball_pos _ _ hR).ne'
  have hbt : volume (Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)]
  have hsub : volume (Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ))
      ≤ volume (Metric.closedBall (0:E3) ((9*m+2 : ℕ) : ℝ)) :=
    measure_mono Metric.ball_subset_closedBall
  have hsc := scalar_ineq m
  calc (1/125 : ENNReal) * volume (Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ))
      ≤ (1/125 : ENNReal) * volume (Metric.closedBall (0:E3) ((9*m+2 : ℕ) : ℝ)) := by
        first
          | exact mul_le_mul' le_rfl hsub
          | gcongr
    _ = (1/125 : ENNReal) * (ENNReal.ofReal (((9*m+2 : ℕ) : ℝ) ^ 3) *
          volume (Metric.closedBall (0:E3) 1)) := by
        first
          | rw [Measure.addHaar_closedBall' volume (0:E3) hR.le]
          | rw [Measure.addHaar_closedBall' (0:E3) hR.le]
        rw [finrank_E3]
    _ = ((1/125 : ENNReal) * ENNReal.ofReal (((9*m+2 : ℕ) : ℝ) ^ 3)) *
          volume (Metric.closedBall (0:E3) 1) := (mul_assoc _ _ _).symm
    _ ≤ (((2*m+1)^3 : ℕ) : ENNReal) * volume (Metric.closedBall (0:E3) 1) := by
        first
          | exact mul_le_mul' hsc le_rfl
          | gcongr
    _ = volume (boxU m) := (vol_box m).symm
    _ ≤ volume (latU ∩ Metric.ball (0:E3) ((9*m+2 : ℕ) : ℝ)) := measure_mono (box_subset m)

lemma ball_density_ge :
    (1/125 : ENNReal) ≤ packingDensity (Metric.closedBall (0:E3) 1) := by
  have hfreq : ∃ᶠ R : ℝ in Filter.atTop, (1/125 : ENNReal) ≤
      volume (latU ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨m, hm⟩ := exists_nat_gt a
    refine ⟨((9*m+2 : ℕ) : ℝ), ?_, ratio_ge m⟩
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    linarith
  have hU : (1/125 : ENNReal) ≤ upperDensity latU := by
    unfold upperDensity
    exact Filter.le_limsup_of_frequently_le hfreq
  unfold packingDensity
  exact le_iSup₂_of_le latP latP_packing hU

theorem main : Hypothesis → Result := by
  intro h K hK
  exact le_trans ball_density_ge (h K hK)
