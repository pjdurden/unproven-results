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
/-- Every convex body in three-space admits a packing by congruent copies
whose upper density exceeds one half. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1/2 : ENNReal) < packingDensity K

-- @@ Proof
open MeasureTheory Metric
open scoped Real

lemma coord_le (x y : E3) (i : Fin 3) :
    |WithLp.ofLp x i - WithLp.ofLp y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  have h := Finset.single_le_sum (f := fun j => dist (WithLp.ofLp x j) (WithLp.ofLp y j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply Real.abs_le_sqrt
  simpa [Real.dist_eq, sq_abs] using h

lemma dist_le_two (x y : E3) (h : ∀ i, |WithLp.ofLp x i - WithLp.ofLp y i| ≤ 1) :
    dist x y ≤ 2 := by
  have hs : ∀ i, dist (WithLp.ofLp x i) (WithLp.ofLp y i) ^ 2 ≤ 1 := fun i => by
    rw [Real.dist_eq, sq_abs]
    have := abs_le.mp (h i)
    nlinarith [this.1, this.2]
  have hsum : ∑ i, dist (WithLp.ofLp x i) (WithLp.ofLp y i) ^ 2 ≤ 4 := by
    calc ∑ i, dist (WithLp.ofLp x i) (WithLp.ofLp y i) ^ 2 ≤ ∑ _i : Fin 3, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => hs i
      _ ≤ 4 := by norm_num
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i, dist (WithLp.ofLp x i) (WithLp.ofLp y i) ^ 2) ≤ √4 := Real.sqrt_le_sqrt hsum
    _ = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)

def cen (z : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun i : Fin 3 => 2 * (z i : ℝ))

lemma cen_apply (z : Fin 3 → ℤ) (i : Fin 3) : WithLp.ofLp (cen z) i = 2 * (z i : ℝ) := rfl

def Q (z : Fin 3 → ℤ) : Set E3 :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico (2 * (z i : ℝ) - 1) (2 * (z i : ℝ) + 1))

lemma mem_Q (x : E3) : x ∈ Q (fun i => ⌊(WithLp.ofLp x i + 1) / 2⌋) := by
  simp only [Q, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
  intro i
  have h1 := Int.floor_le ((WithLp.ofLp x i + 1) / 2)
  have h2 := Int.lt_floor_add_one ((WithLp.ofLp x i + 1) / 2)
  constructor <;> linarith

lemma dist_cen_of_mem_Q {x : E3} {z : Fin 3 → ℤ} (hx : x ∈ Q z) : dist x (cen z) ≤ 2 := by
  apply dist_le_two
  intro i
  simp only [Q, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico] at hx
  have := hx i
  rw [abs_le, cen_apply]
  constructor <;> linarith [this.1, this.2]

lemma cen_dist {z w : Fin 3 → ℤ} (h : z ≠ w) : 2 ≤ dist (cen z) (cen w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : (1:ℝ) ≤ |((z i : ℝ) - (w i : ℝ))| := by
    have h0 : (1:ℤ) ≤ |z i - w i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast h0
  have h3 := coord_le (cen z) (cen w) i
  have h4 : WithLp.ofLp (cen z) i - WithLp.ofLp (cen w) i = 2 * ((z i : ℝ) - w i) := by
    rw [cen_apply, cen_apply]
    ring
  rw [h4, abs_mul, abs_two] at h3
  linarith

lemma vol_Q (z : Fin 3 → ℤ) : volume (Q z) = ENNReal.ofReal 8 := by
  have hS : MeasurableSet
      (Set.univ.pi fun i : Fin 3 => Set.Ico (2 * (z i : ℝ) - 1) (2 * (z i : ℝ) + 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h1 : volume (Q z) =
      volume (Set.univ.pi fun i : Fin 3 => Set.Ico (2 * (z i : ℝ) - 1) (2 * (z i : ℝ) + 1)) := by
    unfold Q
    exact (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hS.nullMeasurableSet
  have h2 : volume (Set.univ.pi fun i : Fin 3 => Set.Ico (2 * (z i : ℝ) - 1) (2 * (z i : ℝ) + 1))
      = ∏ i : Fin 3, ENNReal.ofReal ((2 * (z i : ℝ) + 1) - (2 * (z i : ℝ) - 1)) :=
    Real.volume_pi_Ico
  have h3 : ∀ i : Fin 3, (2 * (z i : ℝ) + 1) - (2 * (z i : ℝ) - 1) = 2 := fun i => by ring
  rw [h1, h2]
  simp only [h3]
  rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2 * 2)]
  norm_num

open EuclideanSpace InnerProductSpace in
lemma vol_ball (x : E3) (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
  rw [volume_ball_fin_three]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

lemma rigid_refl (v : E3) :
    rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) v =
      Metric.closedBall v 1 := by
  ext y
  simp only [rigidCopy, Set.mem_image, Metric.mem_closedBall]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [dist_eq_norm] using hx
  · intro hy
    exact ⟨y - v, by simpa [dist_eq_norm] using hy, by simp⟩

def cubicP : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range fun z : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, cen z)

lemma cubicP_packing : IsPacking (Metric.closedBall (0:E3) 1) cubicP := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact LinearMap.det_id
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hne
    have hzw : z ≠ w := fun h => hne (by subst h; rfl)
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) (cen z)))
      (interior (rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) (cen w)))
    rw [rigid_refl, rigid_refl, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    exact ball_disjoint_ball (by linarith [cen_dist hzw])

def piece (r : ℝ) (z : Fin 3 → ℤ) : Set E3 :=
  {_y : E3 | (Q z ∩ Metric.ball (0:E3) r).Nonempty} ∩ Metric.ball (cen z) 1

lemma piece_meas (r : ℝ) (z : Fin 3 → ℤ) : MeasurableSet (piece r z) := by
  unfold piece
  exact (MeasurableSet.const _).inter isOpen_ball.measurableSet

lemma piece_disj (r : ℝ) : Pairwise (Function.onFun Disjoint (piece r)) := by
  intro z w h
  show Disjoint (piece r z) (piece r w)
  have hd : Disjoint (Metric.ball (cen z) 1) (Metric.ball (cen w) 1) :=
    ball_disjoint_ball (by linarith [cen_dist h])
  exact hd.mono Set.inter_subset_right Set.inter_subset_right

lemma piece_sub (r R : ℝ) (hrR : r + 3 ≤ R) (z : Fin 3 → ℤ) :
    piece r z ⊆ (⋃ p ∈ cubicP, rigidCopy (Metric.closedBall (0:E3) 1) p.1 p.2) ∩
      Metric.ball (0:E3) R := by
  rintro y ⟨⟨x, hxQ, hxB⟩, hy⟩
  refine ⟨Set.mem_iUnion₂.mpr ⟨(LinearIsometryEquiv.refl ℝ E3, cen z), ⟨z, rfl⟩, ?_⟩, ?_⟩
  · show y ∈ rigidCopy (Metric.closedBall (0:E3) 1) (LinearIsometryEquiv.refl ℝ E3) (cen z)
    rw [rigid_refl]
    exact Metric.ball_subset_closedBall hy
  · rw [Metric.mem_ball] at hxB hy ⊢
    have h1 := dist_cen_of_mem_Q hxQ
    have h2 := dist_triangle y (cen z) 0
    have h3 := dist_triangle (cen z) x 0
    rw [dist_comm (cen z) x] at h3
    linarith

lemma piece_term (r : ℝ) (z : Fin 3 → ℤ) :
    ENNReal.ofReal (π / 6) * volume (Q z ∩ Metric.ball (0:E3) r) ≤ volume (piece r z) := by
  by_cases hg : (Q z ∩ Metric.ball (0:E3) r).Nonempty
  · have hp : piece r z = Metric.ball (cen z) 1 :=
      Set.ext fun y => ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    have hm : volume (Q z ∩ Metric.ball (0:E3) r) ≤ volume (Q z) :=
      measure_mono Set.inter_subset_left
    calc ENNReal.ofReal (π / 6) * volume (Q z ∩ Metric.ball (0:E3) r)
        ≤ ENNReal.ofReal (π / 6) * volume (Q z) := by gcongr
      _ = volume (Metric.ball (cen z) 1) := by
          rw [vol_Q, vol_ball (cen z) 1 zero_le_one,
            ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ π / 6)]
          congr 1
          ring
      _ = volume (piece r z) := by rw [hp]
  · rw [Set.not_nonempty_iff_eq_empty.mp hg, measure_empty, mul_zero]
    exact bot_le

lemma ball_cover (r : ℝ) : Metric.ball (0:E3) r ⊆ ⋃ z, Q z ∩ Metric.ball (0:E3) r :=
  fun x hx => Set.mem_iUnion.mpr ⟨_, mem_Q x, hx⟩

lemma key_bound (r : ℝ) :
    ENNReal.ofReal (π / 6) * volume (Metric.ball (0:E3) r) ≤ volume (⋃ z, piece r z) := by
  have hc : volume (Metric.ball (0:E3) r) ≤ ∑' z, volume (Q z ∩ Metric.ball (0:E3) r) :=
    (measure_mono (ball_cover r)).trans (measure_iUnion_le _)
  calc ENNReal.ofReal (π / 6) * volume (Metric.ball (0:E3) r)
      ≤ ENNReal.ofReal (π / 6) * ∑' z, volume (Q z ∩ Metric.ball (0:E3) r) := by gcongr
    _ = ∑' z, ENNReal.ofReal (π / 6) * volume (Q z ∩ Metric.ball (0:E3) r) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' z, volume (piece r z) := ENNReal.tsum_le_tsum fun z => piece_term r z
    _ = volume (⋃ z, piece r z) := (measure_iUnion (piece_disj r) (piece_meas r)).symm

lemma real_ineq (R : ℝ) (hR : 1000 ≤ R) :
    51 / 100 * (4 / 3 * π * R ^ 3) ≤ π / 6 * (4 / 3 * π * (R - 4) ^ 3) := by
  have hπ : (314 / 100 : ℝ) < π := by
    linarith [Real.pi_gt_d2]
  have h0 : 0 ≤ 996 / 1000 * R := by linarith
  have h1 : 996 / 1000 * R ≤ R - 4 := by linarith
  have h2 : (996 / 1000 * R) ^ 3 ≤ (R - 4) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h3 : 314 / 600 * (996 / 1000 * R) ^ 3 ≤ π / 6 * (R - 4) ^ 3 :=
    mul_le_mul (by linarith) h2 (pow_nonneg h0 3) (by positivity)
  have hR3 : 0 ≤ R ^ 3 := pow_nonneg (by linarith) 3
  have h4 : 51 / 100 * R ^ 3 ≤ 314 / 600 * (996 / 1000 * R) ^ 3 := by
    nlinarith [hR3]
  have h5 : 51 / 100 * R ^ 3 ≤ π / 6 * (R - 4) ^ 3 := le_trans h4 h3
  have hp : 0 ≤ 4 / 3 * π := by positivity
  calc 51 / 100 * (4 / 3 * π * R ^ 3) = 4 / 3 * π * (51 / 100 * R ^ 3) := by ring
    _ ≤ 4 / 3 * π * (π / 6 * (R - 4) ^ 3) := mul_le_mul_of_nonneg_left h5 hp
    _ = π / 6 * (4 / 3 * π * (R - 4) ^ 3) := by ring

lemma ratio_bound (R : ℝ) (hR : 1000 ≤ R) :
    ENNReal.ofReal (51 / 100) ≤
      volume ((⋃ p ∈ cubicP, rigidCopy (Metric.closedBall (0:E3) 1) p.1 p.2) ∩
        Metric.ball (0:E3) R) / volume (Metric.ball (0:E3) R) := by
  have hpos : volume (Metric.ball (0:E3) R) ≠ 0 :=
    (measure_ball_pos volume (0:E3) (by linarith : (0:ℝ) < R)).ne'
  have hfin : volume (Metric.ball (0:E3) R) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)]
  calc ENNReal.ofReal (51 / 100) * volume (Metric.ball (0:E3) R)
      ≤ ENNReal.ofReal (π / 6) * volume (Metric.ball (0:E3) (R - 4)) := by
        rw [vol_ball 0 R (by linarith), vol_ball 0 (R - 4) (by linarith),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 51 / 100),
          ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ π / 6)]
        exact ENNReal.ofReal_le_ofReal (real_ineq R hR)
    _ ≤ volume (⋃ z, piece (R - 4) z) := key_bound (R - 4)
    _ ≤ volume ((⋃ p ∈ cubicP, rigidCopy (Metric.closedBall (0:E3) 1) p.1 p.2) ∩
        Metric.ball (0:E3) R) :=
        measure_mono (Set.iUnion_subset fun z => piece_sub (R - 4) R (by linarith) z)

lemma ball_density :
    ENNReal.ofReal (51 / 100) ≤ packingDensity (Metric.closedBall (0:E3) 1) := by
  unfold packingDensity
  refine le_iSup₂_of_le cubicP cubicP_packing ?_
  unfold upperDensity
  have hfreq : ∃ᶠ R in Filter.atTop, ENNReal.ofReal (51 / 100) ≤
      volume ((⋃ p ∈ cubicP, rigidCopy (Metric.closedBall (0:E3) 1) p.1 p.2) ∩
        Metric.ball (0:E3) R) / volume (Metric.ball (0:E3) R) :=
    Filter.Eventually.frequently
      ((Filter.eventually_ge_atTop (1000:ℝ)).mono fun R hR => ratio_bound R hR)
  first
  | exact Filter.le_limsup_of_frequently_le' hfreq
  | exact Filter.le_limsup_of_frequently_le hfreq

lemma half_lt : (1/2 : ENNReal) < ENNReal.ofReal (51 / 100) := by
  have h : (1/2 : ENNReal) = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    simp
  rw [h, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 51 / 100)]
  norm_num

theorem main : Hypothesis → Result := by
  intro h K hK
  calc (1/2 : ENNReal) < ENNReal.ofReal (51 / 100) := half_lt
    _ ≤ packingDensity (Metric.closedBall (0:E3) 1) := ball_density
    _ ≤ packingDensity K := h K hK
