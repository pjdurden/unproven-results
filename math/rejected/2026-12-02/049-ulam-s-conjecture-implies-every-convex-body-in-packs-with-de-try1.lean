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
whose upper density is at least one eighth. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 8 : ENNReal) ≤ packingDensity K

-- @@ Proof
/-- The point `2z` of the cubic lattice `2ℤ³`. -/
def lat (z : Fin 3 → ℤ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => 2 * (z i : ℝ))

lemma lat_apply (z : Fin 3 → ℤ) (i : Fin 3) : lat z i = 2 * (z i : ℝ) := by
  first
    | rfl
    | simp [lat, EuclideanSpace.equiv]
    | simp [lat]

lemma lat_sub (z z' : Fin 3 → ℤ) : lat z - lat z' = lat (z - z') := by
  unfold lat
  rw [← map_sub]
  congr 1
  funext i
  first
    | (simp only [Pi.sub_apply, Int.cast_sub]; ring)
    | (push_cast [Pi.sub_apply]; ring)
    | (simp; ring)

lemma norm_lat (w : Fin 3 → ℤ) :
    ‖lat w‖ = Real.sqrt (∑ i, (2 * (w i : ℝ)) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lat_apply, Real.norm_eq_abs, sq_abs]

lemma norm_lat_le (n : ℕ) (z : Fin 3 → ℤ)
    (hz : z ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ))) :
    ‖lat z‖ ≤ 4 * (n : ℝ) + 1 := by
  have hb : ∀ i, (2 * (z i : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
    intro i
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
    have h1' : -(n : ℝ) ≤ (z i : ℝ) := by exact_mod_cast h1
    have h2' : (z i : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    nlinarith [mul_nonneg (sub_nonneg.2 h2') (by linarith : (0 : ℝ) ≤ (z i : ℝ) + n)]
  have hsum : ∑ i, (2 * (z i : ℝ)) ^ 2 ≤ (4 * (n : ℝ) + 1) ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith [hb 0, hb 1, hb 2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), sq_nonneg (n : ℝ)]
  rw [norm_lat]
  calc Real.sqrt (∑ i, (2 * (z i : ℝ)) ^ 2)
      ≤ Real.sqrt ((4 * (n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * (n : ℝ) + 1 := Real.sqrt_sq (by positivity)

lemma ball_disj {z z' : Fin 3 → ℤ} (hne : z ≠ z') :
    Disjoint (Metric.ball (lat z) 1) (Metric.ball (lat z') 1) := by
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, lat_sub, norm_lat]
  obtain ⟨i, hi⟩ : ∃ i, (z - z') i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    funext j
    have := hcon j
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hw : (1 : ℝ) ≤ (((z - z') i : ℤ) : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |(z - z') i| := Int.one_le_abs hi
    have h2 : (1 : ℝ) ≤ |(((z - z') i : ℤ) : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (((z - z') i : ℤ) : ℝ), abs_nonneg (((z - z') i : ℤ) : ℝ)]
  have h' : (2 * (((z - z') i : ℤ) : ℝ)) ^ 2 ≤ ∑ j, (2 * (((z - z') j : ℤ) : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j => (2 * (((z - z') j : ℤ) : ℝ)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : (1 : ℝ) + 1 = Real.sqrt ((2 : ℝ) ^ 2) := by
    rw [Real.sqrt_sq (by norm_num)]; norm_num
  rw [h2]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma rigidCopy_refl (v : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) v
      = Metric.closedBall v 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa using hx
  · intro hy
    refine ⟨y - v, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hy
    · simp

/-- The cubic packing of unit balls centred at `2ℤ³`. -/
def Pcub : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun z : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, lat z))

lemma Pcub_isPacking : IsPacking (Metric.closedBall (0 : E3) 1) Pcub := by
  constructor
  · rintro p ⟨z, rfl⟩
    first
      | (show LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
         exact LinearMap.det_id)
      | simp
      | exact LinearMap.det_id
  · rintro p ⟨z, rfl⟩ q ⟨z', rfl⟩ hpq
    have hz : z ≠ z' := fun h => hpq (by subst h; rfl)
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (lat z)))
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (lat z')))
    rw [rigidCopy_refl, rigidCopy_refl, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    exact ball_disj hz

lemma key (n : ℕ) :
    (1 / 8 : ENNReal) ≤
      MeasureTheory.volume
          ((⋃ p ∈ Pcub, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
            ∩ Metric.ball (0 : E3) (4 * (n : ℝ) + 2)) /
        MeasureTheory.volume (Metric.ball (0 : E3) (4 * (n : ℝ) + 2)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (2 * n + 1) ^ 3 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → ℤ),
      S = Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ)) := ⟨_, rfl⟩
  have hRpos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have hB0 : MeasureTheory.volume (Metric.ball (0 : E3) (4 * (n : ℝ) + 2)) ≠ 0 :=
    (Metric.measure_ball_pos MeasureTheory.volume (0 : E3) hRpos).ne'
  have hBtop : MeasureTheory.volume (Metric.ball (0 : E3) (4 * (n : ℝ) + 2)) ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top).ne
  have hball : ∀ z : Fin 3 → ℤ, MeasureTheory.volume (Metric.ball (lat z) 1)
      = MeasureTheory.volume (Metric.ball (0 : E3) 1) := by
    intro z
    rw [MeasureTheory.Measure.addHaar_ball_of_pos (μ := MeasureTheory.volume) (lat z) one_pos,
      one_pow, ENNReal.ofReal_one, one_mul]
  have hB : MeasureTheory.volume (Metric.ball (0 : E3) (4 * (n : ℝ) + 2))
      = 8 * (m : ENNReal) * MeasureTheory.volume (Metric.ball (0 : E3) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos (μ := MeasureTheory.volume) (0 : E3) hRpos]
    first
      | rw [finrank_euclideanSpace_fin]
      | simp only [finrank_euclideanSpace_fin]
      | simp only [finrank_euclideanSpace, Fintype.card_fin]
    congr 1
    have h3 : (4 * (n : ℝ) + 2) ^ 3 = ((8 * m : ℕ) : ℝ) := by
      rw [hm]; push_cast; ring
    rw [h3, ENNReal.ofReal_natCast]
    first
      | norm_num
      | simp
      | (push_cast; ring)
  have hcard : S.card = m := by
    first
      | (rw [hS, hm, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Int.card_Icc]
         congr 1
         omega)
      | (rw [hS, hm, Fintype.card_piFinset]
         simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
         congr 1
         omega)
  have hdisj : (↑S : Set (Fin 3 → ℤ)).PairwiseDisjoint (fun z => Metric.ball (lat z) 1) :=
    fun z _ z' _ hne => ball_disj hne
  have hsub : (⋃ z ∈ S, Metric.ball (lat z) 1) ⊆
      (⋃ p ∈ Pcub, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
        ∩ Metric.ball (0 : E3) (4 * (n : ℝ) + 2) := by
    intro y hy
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    constructor
    · refine Set.mem_iUnion₂.2 ⟨(LinearIsometryEquiv.refl ℝ E3, lat z), Set.mem_range_self z, ?_⟩
      show y ∈ rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (lat z)
      rw [rigidCopy_refl]
      exact Metric.ball_subset_closedBall hyz
    · rw [hS] at hz
      have h1 := norm_lat_le n z hz
      rw [Metric.mem_ball] at hyz ⊢
      have h2 := dist_triangle y (lat z) 0
      have h3 : dist (lat z) 0 = ‖lat z‖ := dist_zero_right _
      linarith
  have h8 : (1 / 8 : ENNReal) * 8 = 1 := by
    first
      | exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
      | (rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num))
      | simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBtop), hB]
  calc (1 / 8 : ENNReal) * (8 * (m : ENNReal) * MeasureTheory.volume (Metric.ball (0 : E3) 1))
      = (m : ENNReal) * MeasureTheory.volume (Metric.ball (0 : E3) 1) := by
        rw [← mul_assoc, ← mul_assoc, h8, one_mul]
    _ = ∑ z ∈ S, MeasureTheory.volume (Metric.ball (lat z) 1) := by
        first
          | rw [Finset.sum_congr rfl (fun z _ => hball z), Finset.sum_const, nsmul_eq_mul, hcard]
          | simp only [hball, Finset.sum_const, nsmul_eq_mul, hcard]
    _ = MeasureTheory.volume (⋃ z ∈ S, Metric.ball (lat z) 1) :=
        (MeasureTheory.measure_biUnion_finset hdisj (fun z _ => measurableSet_ball)).symm
    _ ≤ _ := MeasureTheory.measure_mono hsub

lemma ball_density :
    (1 / 8 : ENNReal) ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
  unfold packingDensity
  refine le_iSup₂_of_le Pcub Pcub_isPacking ?_
  unfold upperDensity
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨4 * ((⌈a⌉₊ : ℕ) : ℝ) + 2, ?_, key ⌈a⌉₊⟩
  have h1 := Nat.le_ceil a
  have h0 : (0 : ℝ) ≤ ((⌈a⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem main : Hypothesis → Result := by
  intro h K hK
  exact le_trans ball_density (h K hK)
