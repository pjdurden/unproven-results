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
whose upper density is at least 1/27. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ENNReal.ofReal (1 / 27) ≤ packingDensity K

-- @@ Proof
open MeasureTheory Metric
open scoped InnerProductSpace

lemma exists_orthonormal : ∃ v : Fin 3 → E3, Orthonormal ℝ v :=
  ⟨_, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal⟩

/-- The scaled integer lattice spanned by `2 v i`. -/
def latt (v : Fin 3 → E3) (t : Fin 3 → ℤ) : E3 := ∑ i, ((2 : ℝ) * (t i : ℝ)) • v i

lemma inner_latt {v : Fin 3 → E3} (hv : Orthonormal ℝ v) (t : Fin 3 → ℤ) (i : Fin 3) :
    ⟪v i, latt v t⟫_ℝ = 2 * (t i : ℝ) := by
  unfold latt
  rw [inner_sum]
  simp_rw [real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, hv.1 i]; ring
  · intro j _ hji
    rw [hv.2 hji.symm]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

lemma two_le_dist {v : Fin 3 → E3} (hv : Orthonormal ℝ v) {t s : Fin 3 → ℤ} (h : t ≠ s) :
    2 ≤ dist (latt v t) (latt v s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : |⟪v i, latt v t - latt v s⟫_ℝ| ≤ ‖v i‖ * ‖latt v t - latt v s‖ :=
    abs_real_inner_le_norm _ _
  rw [inner_sub_right, inner_latt hv, inner_latt hv, hv.1 i, one_mul] at h1
  have h2 : (1 : ℝ) ≤ |((t i - s i : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |t i - s i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast this
  have h3 : 2 * (t i : ℝ) - 2 * (s i : ℝ) = 2 * ((t i - s i : ℤ) : ℝ) := by
    push_cast; ring
  rw [h3, abs_mul, abs_two] at h1
  rw [dist_eq_norm]
  linarith

lemma norm_latt_le {v : Fin 3 → E3} (hv : Orthonormal ℝ v) (N : ℕ) (t : Fin 3 → ℤ)
    (ht : ∀ i, |t i| ≤ (N : ℤ)) : ‖latt v t‖ ≤ 6 * (N : ℝ) := by
  unfold latt
  calc ‖∑ i, ((2 : ℝ) * (t i : ℝ)) • v i‖ ≤ ∑ i, ‖((2 : ℝ) * (t i : ℝ)) • v i‖ :=
        norm_sum_le _ _
    _ = ∑ i, 2 * |(t i : ℝ)| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_smul, hv.1 i, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
    _ ≤ ∑ _i : Fin 3, 2 * (N : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have : |(t i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast ht i
        linarith
    _ = 6 * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

lemma ball_disj {v : Fin 3 → E3} (hv : Orthonormal ℝ v) {t s : Fin 3 → ℤ} (h : t ≠ s) :
    Disjoint (ball (latt v t) 1) (ball (latt v s) 1) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_ball] at hx hx'
  have h2 := two_le_dist hv h
  have h3 := dist_triangle (latt v t) x (latt v s)
  rw [dist_comm (latt v t) x] at h3
  linarith

/-- The cubic lattice packing of unit balls. -/
def lattPacking (v : Fin 3 → E3) : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun t : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, latt v t))

lemma rigidCopy_refl (w : E3) :
    rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) w = closedBall w 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [dist_eq_norm] using hx
  · intro hy
    refine ⟨y - w, ?_, by simp⟩
    simpa [dist_eq_norm] using hy

lemma isPacking_latt {v : Fin 3 → E3} (hv : Orthonormal ℝ v) :
    IsPacking (closedBall (0 : E3) 1) (lattPacking v) := by
  unfold IsPacking lattPacking
  refine ⟨?_, ?_⟩
  · rintro p ⟨t, rfl⟩
    show LinearMap.det ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = 1
    have hid : ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [hid, LinearMap.det_id]
  · rintro p ⟨t, rfl⟩ q ⟨s, rfl⟩ hpq
    have hts : t ≠ s := by
      rintro rfl; exact hpq rfl
    show Disjoint
      (interior (rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latt v t)))
      (interior (rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latt v s)))
    rw [rigidCopy_refl, rigidCopy_refl, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    exact ball_disj hv hts

/-- Integer triples with all coordinates in `[-N, N]`. -/
def box (N : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

lemma card_box (N : ℕ) : (box N).card = (2 * N + 1) ^ 3 := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

lemma density_bound {v : Fin 3 → E3} (hv : Orthonormal ℝ v) (N : ℕ) :
    ENNReal.ofReal (1 / 27) ≤
      volume ((⋃ p ∈ lattPacking v, rigidCopy (closedBall (0 : E3) 1) p.1 p.2) ∩
          ball (0 : E3) (6 * (N : ℝ) + 1)) /
        volume (ball (0 : E3) (6 * (N : ℝ) + 1)) := by
  have hR : (0 : ℝ) < 6 * (N : ℝ) + 1 := by positivity
  have hsub : (⋃ t ∈ box N, ball (latt v t) 1) ⊆
      (⋃ p ∈ lattPacking v, rigidCopy (closedBall (0 : E3) 1) p.1 p.2) ∩
        ball (0 : E3) (6 * (N : ℝ) + 1) := by
    intro y hy
    obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.mp hy
    refine ⟨?_, ?_⟩
    · have hmem : (LinearIsometryEquiv.refl ℝ E3, latt v t) ∈ lattPacking v := ⟨t, rfl⟩
      refine Set.mem_biUnion hmem ?_
      show y ∈ rigidCopy (closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) (latt v t)
      rw [rigidCopy_refl]
      exact ball_subset_closedBall hy
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at ht
      have hn : ‖latt v t‖ ≤ 6 * (N : ℝ) :=
        norm_latt_le hv N t (fun i => abs_le.mpr (ht i))
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - latt v t) + latt v t‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - latt v t‖ + ‖latt v t‖ := norm_add_le _ _
        _ < 6 * (N : ℝ) + 1 := by linarith
  have hdisj : Set.PairwiseDisjoint (↑(box N) : Set (Fin 3 → ℤ))
      (fun t => ball (latt v t) 1) := by
    intro a _ b _ hab
    exact ball_disj hv hab
  have hcenter : ∀ t ∈ box N, volume (ball (latt v t) (1 : ℝ)) = volume (ball (0 : E3) 1) :=
    fun t _ => Measure.addHaar_ball_center (μ := volume) _ _
  have hvol : volume (⋃ t ∈ box N, ball (latt v t) 1) =
      ((box N).card : ENNReal) * volume (ball (0 : E3) 1) := by
    rw [measure_biUnion_finset hdisj (fun t _ => measurableSet_ball),
      Finset.sum_congr rfl hcenter, Finset.sum_const, nsmul_eq_mul]
  have hball : volume (ball (0 : E3) (6 * (N : ℝ) + 1)) =
      ENNReal.ofReal ((6 * (N : ℝ) + 1) ^ 3) * volume (ball (0 : E3) 1) := by
    rw [Measure.addHaar_ball_of_pos (μ := volume) (0 : E3) hR, finrank_euclideanSpace_fin]
  have hpos : volume (ball (0 : E3) (6 * (N : ℝ) + 1)) ≠ 0 :=
    (measure_ball_pos volume (0 : E3) hR).ne'
  have hfin : volume (ball (0 : E3) (6 * (N : ℝ) + 1)) ≠ ⊤ := measure_ball_lt_top.ne
  have hm : ENNReal.ofReal (1 / 27 * (6 * (N : ℝ) + 1) ^ 3) =
      ENNReal.ofReal (1 / 27) * ENNReal.ofReal ((6 * (N : ℝ) + 1) ^ 3) :=
    ENNReal.ofReal_mul (by norm_num)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)]
  calc ENNReal.ofReal (1 / 27) * volume (ball (0 : E3) (6 * (N : ℝ) + 1))
      = ENNReal.ofReal (1 / 27 * (6 * (N : ℝ) + 1) ^ 3) * volume (ball (0 : E3) 1) := by
        rw [hball, hm, mul_assoc]
    _ ≤ ((box N).card : ENNReal) * volume (ball (0 : E3) 1) := by
        gcongr
        rw [card_box, ← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        nlinarith [sq_nonneg (N : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    _ = volume (⋃ t ∈ box N, ball (latt v t) 1) := hvol.symm
    _ ≤ _ := measure_mono hsub

lemma upperDensity_latt {v : Fin 3 → E3} (hv : Orthonormal ℝ v) :
    ENNReal.ofReal (1 / 27) ≤
      upperDensity (⋃ p ∈ lattPacking v, rigidCopy (closedBall (0 : E3) 1) p.1 p.2) := by
  unfold upperDensity
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨6 * ((⌈a⌉₊ : ℕ) : ℝ) + 1, ?_, density_bound hv ⌈a⌉₊⟩
  have h1 := Nat.le_ceil a
  have h2 : (0 : ℝ) ≤ ((⌈a⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro K hK
  obtain ⟨v, hv⟩ := exists_orthonormal
  have h1 : ENNReal.ofReal (1 / 27) ≤ packingDensity (closedBall (0 : E3) 1) := by
    unfold packingDensity
    exact le_iSup₂_of_le (lattPacking v) (isPacking_latt hv) (upperDensity_latt hv)
  exact h1.trans (hH K hK)
