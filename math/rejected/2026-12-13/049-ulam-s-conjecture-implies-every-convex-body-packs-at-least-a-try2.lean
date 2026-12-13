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
/-- Every convex body in three-space can be packed by congruent copies with
density at least `vol(unit ball)/8 = π/6`, i.e. more than half of space. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    MeasureTheory.volume (Metric.ball (0 : E3) 1) / 8 ≤ packingDensity K

-- @@ Proof
open MeasureTheory Metric Filter

/-- The lattice point `2k`. -/
def latPt (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun i => 2 * (k i : ℝ))

lemma latPt_apply (k : Fin 3 → ℤ) (i : Fin 3) : latPt k i = 2 * (k i : ℝ) := rfl

lemma coord_le_norm (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  calc |v i| = Real.sqrt (‖v i‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    _ ≤ _ := Real.sqrt_le_sqrt h

lemma norm_le_two (w : E3) (h : ∀ i, |w i| ≤ 1) : ‖w‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have a0 := abs_nonneg (w 0)
  have a1 := abs_nonneg (w 1)
  have a2 := abs_nonneg (w 2)
  have hs : |w 0| ^ 2 + |w 1| ^ 2 + |w 2| ^ 2 ≤ 2 ^ 2 := by nlinarith
  calc Real.sqrt (|w 0| ^ 2 + |w 1| ^ 2 + |w 2| ^ 2) ≤ Real.sqrt (2 ^ 2) :=
        Real.sqrt_le_sqrt hs
    _ = 2 := Real.sqrt_sq (by norm_num)

lemma two_le_dist {k k' : Fin 3 → ℤ} (h : k ≠ k') : 2 ≤ dist (latPt k) (latPt k') := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  have h1 : (1 : ℤ) ≤ |k i - k' i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h2 : (1 : ℝ) ≤ |(k i : ℝ) - k' i| := by exact_mod_cast h1
  rw [dist_eq_norm]
  have h3 := coord_le_norm (latPt k - latPt k') i
  have e : (latPt k - latPt k') i = latPt k i - latPt k' i := by
    first | rfl | simp
  have h4 : (latPt k - latPt k') i = 2 * ((k i : ℝ) - k' i) := by
    rw [e, latPt_apply, latPt_apply]; ring
  have h5 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  rw [h4, abs_mul, h5] at h3
  linarith

lemma rigidCopy_ball (v : E3) :
    rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) v = closedBall v 1 := by
  unfold rigidCopy
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_closedBall, dist_zero_right] at hx
    simpa using hx
  · intro hy
    refine ⟨y - v, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hy
    · simp

/-- The simple cubic packing of unit balls. -/
def cubicP : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun k : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, latPt k))

def cubicU : Set E3 := ⋃ p ∈ cubicP, rigidCopy (closedBall (0 : E3) 1) p.1 p.2

lemma cubic_isPacking : IsPacking (closedBall (0 : E3) 1) cubicP := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨k, rfl⟩
    first | simp | exact LinearMap.det_id
  · rintro p ⟨k, rfl⟩ q ⟨k', rfl⟩ hpq
    have hk : k ≠ k' := by
      rintro rfl
      exact hpq rfl
    show Disjoint
      (interior (rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latPt k)))
      (interior (rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latPt k')))
    rw [rigidCopy_ball, rigidCopy_ball, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    apply ball_disjoint_ball
    have := two_le_dist hk
    linarith

lemma ball_sub_U (k : Fin 3 → ℤ) : closedBall (latPt k) 1 ⊆ cubicU := by
  intro x hx
  unfold cubicU
  refine Set.mem_iUnion₂.mpr ⟨(LinearIsometryEquiv.refl ℝ E3, latPt k),
    Set.mem_range.mpr ⟨k, rfl⟩, ?_⟩
  show x ∈ rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latPt k)
  rw [rigidCopy_ball]
  exact hx

def cell (k : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, x i ∈ Set.Icc (2 * (k i : ℝ) - 1) (2 * (k i : ℝ) + 1)}

lemma mem_cell {k : Fin 3 → ℤ} {x : E3} :
    x ∈ cell k ↔ ∀ i, x i ∈ Set.Icc (2 * (k i : ℝ) - 1) (2 * (k i : ℝ) + 1) := Iff.rfl

lemma volume_cell (k : Fin 3 → ℤ) : volume (cell k) = 8 := by
  have hpre : cell k = (WithLp.ofLp : E3 → (Fin 3 → ℝ)) ⁻¹'
      (Set.Icc (fun i => 2 * (k i : ℝ) - 1) (fun i => 2 * (k i : ℝ) + 1)) := by
    ext x
    rw [mem_cell, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.le_def]
    constructor
    · intro h
      exact ⟨fun i => (Set.mem_Icc.mp (h i)).1, fun i => (Set.mem_Icc.mp (h i)).2⟩
    · intro h i
      exact Set.mem_Icc.mpr ⟨h.1 i, h.2 i⟩
  rw [hpre]
  first
  | rw [(PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
      measurableSet_Icc.nullMeasurableSet]
  | rw [(PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage measurableSet_Icc]
  rw [Real.volume_Icc_pi]
  have h2 : ∀ i : Fin 3, (2 * (k i : ℝ) + 1) - (2 * (k i : ℝ) - 1) = 2 := fun i => by ring
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  first
  | (rw [ENNReal.ofReal_ofNat]; norm_num)
  | norm_num
  | simp

def latS (R : ℝ) : Set (Fin 3 → ℤ) := {k | ‖latPt k‖ < R - 1}

lemma cubic_key (R : ℝ) :
    volume (ball (0 : E3) (R - 3)) * (volume (ball (0 : E3) 1) / 8)
      ≤ volume (cubicU ∩ ball (0 : E3) R) := by
  have hSc : (latS R).Countable := Set.to_countable _
  have hcov : ball (0 : E3) (R - 3) ⊆ ⋃ k ∈ latS R, cell k := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have hc : ∀ i, |x i - 2 * ((round (x i / 2) : ℤ) : ℝ)| ≤ 1 := by
      intro i
      have h := abs_sub_round (x i / 2)
      have e : x i - 2 * ((round (x i / 2) : ℤ) : ℝ)
          = 2 * (x i / 2 - round (x i / 2)) := by ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℤ, ∀ i, |x i - 2 * (k i : ℝ)| ≤ 1 :=
      ⟨fun i => round (x i / 2), hc⟩
    have hw : ‖x - latPt k‖ ≤ 2 := by
      apply norm_le_two
      intro i
      have e : (x - latPt k) i = x i - latPt k i := by
        first | rfl | simp
      rw [e, latPt_apply]
      exact hk i
    have hn : ‖latPt k‖ < R - 1 := by
      have h1 := norm_sub_le x (x - latPt k)
      rw [sub_sub_cancel] at h1
      linarith
    refine Set.mem_iUnion₂.mpr ⟨k, (show k ∈ latS R from hn), mem_cell.mpr fun i => ?_⟩
    have := abs_le.mp (hk i)
    exact Set.mem_Icc.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  have h1 : volume (ball (0 : E3) (R - 3)) ≤ ∑' _k : latS R, (8 : ENNReal) := by
    calc volume (ball (0 : E3) (R - 3)) ≤ volume (⋃ k ∈ latS R, cell k) := measure_mono hcov
      _ ≤ ∑' k : latS R, volume (cell k) := by
          first
          | exact measure_biUnion_le volume hSc _
          | exact measure_biUnion_le hSc _
      _ = ∑' _k : latS R, (8 : ENNReal) := tsum_congr (fun k => volume_cell k)
  have hd : (latS R).PairwiseDisjoint (fun k => ball (latPt k) 1) := by
    intro k _ k' _ hk
    exact ball_disjoint_ball (by linarith [two_le_dist hk])
  have hmeas : ∀ k ∈ latS R, MeasurableSet (ball (latPt k) 1) :=
    fun _ _ => measurableSet_ball
  have hsub : (⋃ k ∈ latS R, ball (latPt k) 1) ⊆ cubicU ∩ ball (0 : E3) R := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    have hk' : ‖latPt k‖ < R - 1 := hk
    refine ⟨ball_sub_U k (ball_subset_closedBall hxk), ?_⟩
    rw [mem_ball, dist_eq_norm] at hxk
    rw [mem_ball, dist_zero_right]
    have h1 := norm_add_le (x - latPt k) (latPt k)
    rw [sub_add_cancel] at h1
    linarith
  have h2 : ∑' _k : latS R, volume (ball (0 : E3) 1) ≤ volume (cubicU ∩ ball (0 : E3) R) := by
    calc ∑' _k : latS R, volume (ball (0 : E3) 1)
        = ∑' k : latS R, volume (ball (latPt k) 1) :=
          tsum_congr (fun k => (Measure.addHaar_ball_center volume (latPt k) 1).symm)
      _ = volume (⋃ k ∈ latS R, ball (latPt k) 1) := (measure_biUnion hSc hd hmeas).symm
      _ ≤ _ := measure_mono hsub
  calc volume (ball (0 : E3) (R - 3)) * (volume (ball (0 : E3) 1) / 8)
      ≤ (∑' _k : latS R, (8 : ENNReal)) * (volume (ball (0 : E3) 1) / 8) := by
        first
        | exact mul_le_mul_of_nonneg_right h1 (zero_le _)
        | gcongr
    _ = ∑' _k : latS R, (8 : ENNReal) * (volume (ball (0 : E3) 1) / 8) :=
        ENNReal.tsum_mul_right.symm
    _ ≤ ∑' _k : latS R, volume (ball (0 : E3) 1) :=
        ENNReal.tsum_le_tsum (fun _ => ENNReal.mul_div_le)
    _ ≤ _ := h2

theorem cubic_density : volume (ball (0 : E3) 1) / 8 ≤ upperDensity cubicU := by
  apply ENNReal.le_of_forall_lt_one_mul_le
  intro a ha
  have hat : a ≠ ⊤ := ne_top_of_lt ha
  have ht1 : a.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).mpr ha
    simpa using this
  have hball : ∀ r : ℝ, 0 < r →
      volume (ball (0 : E3) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : E3) 1) := by
    intro r hr
    rw [Measure.addHaar_ball_of_pos volume (0 : E3) hr, finrank_euclideanSpace_fin]
  unfold upperDensity
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_) (by isBoundedDefault)
  refine Filter.eventually_atTop.mpr ⟨max 4 (9 / (1 - a.toReal)), fun R hR => ?_⟩
  have hR4 : 4 ≤ R := le_of_max_le_left hR
  have h9 : 9 ≤ R * (1 - a.toReal) :=
    (div_le_iff₀ (by linarith)).mp (le_of_max_le_right hR)
  have hreal : a.toReal * R ^ 3 ≤ (R - 3) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg R)]
  have hW : a * volume (ball (0 : E3) R) ≤ volume (ball (0 : E3) (R - 3)) := by
    rw [hball R (by linarith), hball (R - 3) (by linarith), ← mul_assoc,
      ← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    first
    | exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal) (zero_le _)
    | (gcongr ?_ * _; exact ENNReal.ofReal_le_ofReal hreal)
  have hW0 : volume (ball (0 : E3) R) ≠ 0 :=
    (measure_ball_pos volume (0 : E3) (by linarith)).ne'
  have hWt : volume (ball (0 : E3) R) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl hWt)]
  calc a * (volume (ball (0 : E3) 1) / 8) * volume (ball (0 : E3) R)
      = a * volume (ball (0 : E3) R) * (volume (ball (0 : E3) 1) / 8) := by
        first | ring | exact mul_right_comm _ _ _
    _ ≤ volume (ball (0 : E3) (R - 3)) * (volume (ball (0 : E3) 1) / 8) := by
        first
        | exact mul_le_mul_of_nonneg_right hW (zero_le _)
        | gcongr
    _ ≤ volume (cubicU ∩ ball (0 : E3) R) := cubic_key R

theorem ball_packingDensity_ge :
    volume (ball (0 : E3) 1) / 8 ≤ packingDensity (closedBall (0 : E3) 1) := by
  unfold packingDensity
  exact le_iSup₂_of_le cubicP cubic_isPacking cubic_density

theorem main : Hypothesis → Result := by
  intro h K hK
  exact le_trans ball_packingDensity_ge (h K hK)
