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
/-- Every convex body in three-space admits an actual packing by congruent copies
whose upper density exceeds 7/10. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∃ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K P ∧
      ENNReal.ofReal (7 / 10) < upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)

-- @@ Proof
open MeasureTheory Metric

def ptE (n : Fin 3 → ℤ) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => Real.sqrt 2 * (n i : ℝ))

lemma ptE_apply (n : Fin 3 → ℤ) (i : Fin 3) : ptE n i = Real.sqrt 2 * (n i : ℝ) := rfl

def bx : Fin 3 → ℝ := ![Real.sqrt 2, Real.sqrt 2, 2 * Real.sqrt 2]

def boxB : Set E3 :=
  (fun y : E3 => WithLp.ofLp y) ⁻¹'
    (Set.univ.pi fun i : Fin 3 => Set.Ico (0 : ℝ) (bx i))

def sqd (n m : Fin 3 → ℤ) : ℤ :=
  (n 0 - m 0) * (n 0 - m 0) + (n 1 - m 1) * (n 1 - m 1) + (n 2 - m 2) * (n 2 - m 2)

def fccP : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  {p | p.1 = 1 ∧ ∃ n : Fin 3 → ℤ, (n 0 + n 1 + n 2) % 2 = 0 ∧ p.2 = ptE n}

def fccU : Set E3 := ⋃ p ∈ fccP, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2

def pts (R : ℝ) : Set E3 :=
  {v | ∃ n : Fin 3 → ℤ, (n 0 + n 1 + n 2) % 2 = 0 ∧ v = ptE n ∧ ‖v‖ < R - 1}

lemma fcc_coord_shift (v x : E3) (i : Fin 3) : (-v + x) i = -(v i) + x i := by
  first | rfl | simp

lemma fcc_mem_boxB {y : E3} : y ∈ boxB ↔ ∀ i, 0 ≤ y i ∧ y i < bx i :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

lemma fcc_mem_boxB_of {y : E3} (h0 : 0 ≤ y 0 ∧ y 0 < Real.sqrt 2)
    (h1 : 0 ≤ y 1 ∧ y 1 < Real.sqrt 2) (h2 : 0 ≤ y 2 ∧ y 2 < 2 * Real.sqrt 2) :
    y ∈ boxB := by
  rw [fcc_mem_boxB]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma fcc_ofLp_pres :
    MeasurePreserving (fun y : E3 => WithLp.ofLp y) volume volume := by
  first
  | exact PiLp.volume_preserving_ofLp
  | exact PiLp.volume_preserving_ofLp (Fin 3)
  | exact PiLp.volume_preserving_ofLp (ι := Fin 3)
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)

lemma fcc_vol_boxB : volume boxB = ENNReal.ofReal (4 * Real.sqrt 2) := by
  have hm : MeasurableSet (Set.univ.pi fun i : Fin 3 => Set.Ico (0 : ℝ) (bx i)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  rw [boxB, fcc_ofLp_pres.measure_preimage hm.nullMeasurableSet,
    Real.volume_pi_Ico, Fin.prod_univ_three]
  simp only [sub_zero]
  rw [show bx 0 = Real.sqrt 2 from rfl, show bx 1 = Real.sqrt 2 from rfl,
    show bx 2 = 2 * Real.sqrt 2 from rfl, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
    ← ENNReal.ofReal_mul (mul_self_nonneg (Real.sqrt 2))]
  congr 1
  have h := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination 2 * Real.sqrt 2 * h

lemma fcc_norm_le_of_mem_boxB {y : E3} (hy : y ∈ boxB) : ‖y‖ ≤ 4 := by
  rw [fcc_mem_boxB] at hy
  obtain ⟨a0, b0⟩ := hy 0
  obtain ⟨a1, b1⟩ := hy 1
  obtain ⟨a2, b2⟩ := hy 2
  change y 0 < Real.sqrt 2 at b0
  change y 1 < Real.sqrt 2 at b1
  change y 2 < 2 * Real.sqrt 2 at b2
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 ≤ 16 := by
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [mul_le_mul b0.le b0.le a0 hs, mul_le_mul b1.le b1.le a1 hs,
      mul_le_mul b2.le b2.le a2 (by positivity : (0:ℝ) ≤ 2 * Real.sqrt 2)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  calc Real.sqrt (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hsq
    _ = 4 := by rw [show (16:ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma fcc_exists_cell (x : E3) :
    ∃ n : Fin 3 → ℤ, (n 0 + n 1 + n 2) % 2 = 0 ∧ -ptE n + x ∈ boxB := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌊x 0 / Real.sqrt 2⌋ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = ⌊x 1 / Real.sqrt 2⌋ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = (a + b) % 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = ⌊(x 2 / Real.sqrt 2 - (p : ℝ)) / 2⌋ := ⟨_, rfl⟩
  obtain ⟨n, hn0, hn1, hn2⟩ : ∃ n : Fin 3 → ℤ, n 0 = a ∧ n 1 = b ∧ n 2 = 2 * c + p :=
    ⟨![a, b, 2 * c + p], rfl, rfl, rfl⟩
  refine ⟨n, ?_, ?_⟩
  · rw [hn0, hn1, hn2]; omega
  · have ha1 : (a : ℝ) ≤ x 0 / Real.sqrt 2 := by rw [ha]; exact Int.floor_le _
    have ha2 : x 0 / Real.sqrt 2 < a + 1 := by rw [ha]; exact Int.lt_floor_add_one _
    have hb1 : (b : ℝ) ≤ x 1 / Real.sqrt 2 := by rw [hb]; exact Int.floor_le _
    have hb2 : x 1 / Real.sqrt 2 < b + 1 := by rw [hb]; exact Int.lt_floor_add_one _
    have hc1 : (c : ℝ) ≤ (x 2 / Real.sqrt 2 - p) / 2 := by rw [hc]; exact Int.floor_le _
    have hc2 : (x 2 / Real.sqrt 2 - p) / 2 < c + 1 := by rw [hc]; exact Int.lt_floor_add_one _
    have ha1' := (le_div_iff₀ hs).1 ha1
    have ha2' := (div_lt_iff₀ hs).1 ha2
    have hb1' := (le_div_iff₀ hs).1 hb1
    have hb2' := (div_lt_iff₀ hs).1 hb2
    have hc1' : 2 * (c : ℝ) + p ≤ x 2 / Real.sqrt 2 := by
      have := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).1 hc1; linarith
    have hc2' : x 2 / Real.sqrt 2 < 2 * (c : ℝ) + p + 2 := by
      have := (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).1 hc2; linarith
    have hc1'' := (le_div_iff₀ hs).1 hc1'
    have hc2'' := (div_lt_iff₀ hs).1 hc2'
    apply fcc_mem_boxB_of
    · rw [fcc_coord_shift, ptE_apply, hn0]; constructor <;> linarith
    · rw [fcc_coord_shift, ptE_apply, hn1]; constructor <;> linarith
    · rw [fcc_coord_shift, ptE_apply, hn2]; push_cast; constructor <;> linarith

lemma fcc_two_le_sumsq (d0 d1 d2 : ℤ) (hp : (d0 + d1 + d2) % 2 = 0)
    (hne : d0 * d0 + d1 * d1 + d2 * d2 ≠ 0) : 2 ≤ d0 * d0 + d1 * d1 + d2 * d2 := by
  by_contra h
  rw [not_le] at h
  have q0 := mul_self_nonneg d0
  have q1 := mul_self_nonneg d1
  have q2 := mul_self_nonneg d2
  have b0 : -1 ≤ d0 ∧ d0 ≤ 1 := by constructor <;> nlinarith
  have b1 : -1 ≤ d1 ∧ d1 ≤ 1 := by constructor <;> nlinarith
  have b2 : -1 ≤ d2 ∧ d2 ≤ 1 := by constructor <;> nlinarith
  obtain ⟨l0, u0⟩ := b0
  obtain ⟨l1, u1⟩ := b1
  obtain ⟨l2, u2⟩ := b2
  interval_cases d0 <;> interval_cases d1 <;> interval_cases d2 <;> omega

lemma fcc_dist_ptE (n m : Fin 3 → ℤ) :
    dist (ptE n) (ptE m) = Real.sqrt (2 * (sqd n m : ℝ)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  congr 1
  simp only [ptE_apply, Real.dist_eq, sq_abs, sqd]
  push_cast
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (((n 0 : ℝ) - m 0) ^ 2 + ((n 1 : ℝ) - m 1) ^ 2 + ((n 2 : ℝ) - m 2) ^ 2) * h

lemma fcc_two_le_dist {n m : Fin 3 → ℤ} (hn : (n 0 + n 1 + n 2) % 2 = 0)
    (hm : (m 0 + m 1 + m 2) % 2 = 0) (hne : ptE n ≠ ptE m) :
    2 ≤ dist (ptE n) (ptE m) := by
  have hD0 : sqd n m ≠ 0 := by
    intro h
    apply hne
    rw [← dist_eq_zero, fcc_dist_ptE, h]
    simp
  have hD2 : 2 ≤ sqd n m :=
    fcc_two_le_sumsq (n 0 - m 0) (n 1 - m 1) (n 2 - m 2) (by omega) hD0
  have hR : (4:ℝ) ≤ 2 * (sqd n m : ℝ) := by
    have : (2:ℝ) ≤ (sqd n m : ℝ) := by exact_mod_cast hD2
    linarith
  rw [fcc_dist_ptE]
  calc (2:ℝ) = Real.sqrt 4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (2 * (sqd n m : ℝ)) := Real.sqrt_le_sqrt hR

lemma fcc_rigidCopy_one (v : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) 1 v = Metric.closedBall v 1 := by
  have h1 : ∀ y : E3, (1 : E3 ≃ₗᵢ[ℝ] E3) y = y := fun y => rfl
  ext x
  simp only [rigidCopy, Set.mem_image, h1, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_right]; exact hy
  · intro hx
    exact ⟨x - v, by rwa [dist_eq_norm] at hx, sub_add_cancel x v⟩

lemma fcc_det_one :
    LinearMap.det ((1 : E3 ≃ₗᵢ[ℝ] E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 := by
  have : ((1 : E3 ≃ₗᵢ[ℝ] E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = LinearMap.id :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_id]

lemma fcc_isPacking : IsPacking (Metric.closedBall (0 : E3) 1) fccP := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨h1, -⟩
    rw [h1]; exact fcc_det_one
  · rintro p ⟨hp1, n, hn, hpn⟩ q ⟨hq1, m, hm, hqm⟩ hpq
    have hne : ptE n ≠ ptE m := by
      intro h; apply hpq
      exact Prod.ext (hp1.trans hq1.symm) (by rw [hpn, hqm, h])
    rw [hp1, hpn, hq1, hqm, fcc_rigidCopy_one, fcc_rigidCopy_one,
      interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
    exact Metric.ball_disjoint_ball (by have := fcc_two_le_dist hn hm hne; linarith)

lemma fcc_ball_subset {n : Fin 3 → ℤ} (hn : (n 0 + n 1 + n 2) % 2 = 0) :
    Metric.ball (ptE n) 1 ⊆ fccU := by
  intro x hx
  unfold fccU
  refine Set.mem_biUnion (x := ((1 : E3 ≃ₗᵢ[ℝ] E3), ptE n))
    (show ((1 : E3 ≃ₗᵢ[ℝ] E3), ptE n) ∈ fccP from ⟨rfl, n, hn, rfl⟩) ?_
  show x ∈ rigidCopy (Metric.closedBall (0 : E3) 1) 1 (ptE n)
  rw [fcc_rigidCopy_one]
  exact Metric.ball_subset_closedBall hx

lemma fcc_vol_ball (x : E3) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (4 * Real.pi / 3) := by
  have key : ∀ t : ℝ, t = 3 →
      Real.sqrt Real.pi ^ 3 / Real.Gamma (t / 2 + 1) = 4 * Real.pi / 3 := by
    rintro t rfl
    have h1 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
      rw [show (3:ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have h2 : Real.Gamma (3 / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), h1]; ring
    rw [h2, div_eq_iff (by positivity),
      show Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi by ring,
      Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, key _ (by norm_num)]

set_option maxHeartbeats 1000000 in
lemma fcc_ratio_bound (R : ℝ) (hR : 5000 ≤ R) :
    ENNReal.ofReal (701 / 1000) ≤
      volume (fccU ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) := by
  have hR0 : 0 ≤ R := by linarith
  have hR5 : 0 ≤ R - 5 := by linarith
  have hpi := Real.pi_gt_three
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hA : 0 < 4 * Real.pi / 3 := by positivity
  have hw : 0 < 4 * Real.sqrt 2 := by positivity
  have hwA : 0 < 4 * Real.sqrt 2 / (4 * Real.pi / 3) := by positivity
  have hSc : (pts R).Countable :=
    (Set.countable_range ptE).mono (by rintro v ⟨n, -, rfl, -⟩; exact ⟨n, rfl⟩)
  have hcov : Metric.ball (0 : E3) (R - 5) ⊆
      ⋃ v ∈ pts R, (fun x => -v + x) ⁻¹' boxB := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := fcc_exists_cell x
    have hd := fcc_norm_le_of_mem_boxB hxn
    have hx' : ‖x‖ < R - 5 := mem_ball_zero_iff.1 hx
    have hpt : ‖ptE n‖ < R - 1 := by
      have e : ptE n = x - (-ptE n + x) := by abel
      have := norm_sub_le x (-ptE n + x)
      rw [← e] at this
      linarith
    exact Set.mem_biUnion (x := ptE n) ⟨n, hn, rfl, hpt⟩ hxn
  have hcovvol : volume (Metric.ball (0 : E3) (R - 5)) ≤
      ∑' v : pts R, ENNReal.ofReal (4 * Real.sqrt 2) := by
    calc volume (Metric.ball (0 : E3) (R - 5))
        ≤ volume (⋃ v ∈ pts R, (fun x => -v + x) ⁻¹' boxB) := measure_mono hcov
      _ ≤ ∑' v : pts R, volume ((fun x => -(v : E3) + x) ⁻¹' boxB) :=
          measure_biUnion_le volume hSc _
      _ = ∑' v : pts R, ENNReal.ofReal (4 * Real.sqrt 2) :=
          tsum_congr fun v => by rw [measure_preimage_add, fcc_vol_boxB]
  have hdisj : (pts R).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    rintro v ⟨n, hn, rfl, -⟩ w ⟨m, hm, rfl, -⟩ hvw
    exact Metric.ball_disjoint_ball (by have := fcc_two_le_dist hn hm hvw; linarith)
  have hpackvol : ∑' v : pts R, ENNReal.ofReal (4 * Real.pi / 3) ≤
      volume (fccU ∩ Metric.ball (0 : E3) R) := by
    calc ∑' v : pts R, ENNReal.ofReal (4 * Real.pi / 3)
        = ∑' v : pts R, volume (Metric.ball (v : E3) 1) :=
          tsum_congr fun v => by rw [fcc_vol_ball, ENNReal.ofReal_one, one_pow, one_mul]
      _ = volume (⋃ v ∈ pts R, Metric.ball v 1) :=
          (measure_biUnion hSc hdisj (fun v _ => measurableSet_ball)).symm
      _ ≤ volume (fccU ∩ Metric.ball (0 : E3) R) := by
          apply measure_mono
          intro x hx
          rw [Set.mem_iUnion₂] at hx
          obtain ⟨v, ⟨n, hn, rfl, hvR⟩, hxv⟩ := hx
          refine ⟨fcc_ball_subset hn hxv, ?_⟩
          rw [mem_ball_zero_iff]
          have h1 := dist_triangle x (ptE n) 0
          rw [dist_zero_right, dist_zero_right] at h1
          have h2 := Metric.mem_ball.1 hxv
          linarith
  have hk : ENNReal.ofReal (4 * Real.sqrt 2) =
      ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := by
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    field_simp
  have hmain : volume (Metric.ball (0 : E3) (R - 5)) ≤
      volume (fccU ∩ Metric.ball (0 : E3) R) *
        ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := by
    calc volume (Metric.ball (0 : E3) (R - 5))
        ≤ ∑' v : pts R, ENNReal.ofReal (4 * Real.sqrt 2) := hcovvol
      _ = (∑' v : pts R, ENNReal.ofReal (4 * Real.pi / 3)) *
            ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := by
          rw [hk]; exact ENNReal.tsum_mul_right
      _ ≤ volume (fccU ∩ Metric.ball (0 : E3) R) *
            ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := by
          gcongr
  have hfin := ENNReal.div_le_of_le_mul hmain
  have hs2 : Real.sqrt 2 < 141422 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have k2 : 701 / 1000 * (4 * Real.sqrt 2) ≤ (999 / 1000) ^ 3 * (4 * Real.pi / 3) := by
    nlinarith
  have hab : 999 / 1000 * R ≤ R - 5 := by linarith
  have hcube : (999 / 1000 * R) ^ 3 ≤ (R - 5) ^ 3 := by
    have ha : 0 ≤ 999 / 1000 * R := by linarith
    have h := mul_nonneg (sub_nonneg.2 hab)
      (add_nonneg (add_nonneg (sq_nonneg (R - 5)) (mul_nonneg ha hR5)) (sq_nonneg (999 / 1000 * R)))
    nlinarith [h]
  have hreal : 701 / 1000 * (R ^ 3 * (4 * Real.pi / 3)) ≤
      (R - 5) ^ 3 * (4 * Real.pi / 3) / (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := by
    rw [div_div_eq_mul_div, le_div_iff₀ hw]
    calc 701 / 1000 * (R ^ 3 * (4 * Real.pi / 3)) * (4 * Real.sqrt 2)
        = R ^ 3 * (4 * Real.pi / 3) * (701 / 1000 * (4 * Real.sqrt 2)) := by ring
      _ ≤ R ^ 3 * (4 * Real.pi / 3) * ((999 / 1000) ^ 3 * (4 * Real.pi / 3)) :=
          mul_le_mul_of_nonneg_left k2 (mul_nonneg (pow_nonneg hR0 3) hA.le)
      _ = (999 / 1000 * R) ^ 3 * (4 * Real.pi / 3) * (4 * Real.pi / 3) := by ring
      _ ≤ (R - 5) ^ 3 * (4 * Real.pi / 3) * (4 * Real.pi / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcube hA.le) hA.le
  have e1 : ENNReal.ofReal (701 / 1000) * volume (Metric.ball (0 : E3) R) =
      ENNReal.ofReal (701 / 1000 * (R ^ 3 * (4 * Real.pi / 3))) := by
    rw [fcc_vol_ball, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 701 / 1000),
      ENNReal.ofReal_mul (pow_nonneg hR0 3), ENNReal.ofReal_pow hR0]
  have e2 : volume (Metric.ball (0 : E3) (R - 5)) /
      ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) =
      ENNReal.ofReal ((R - 5) ^ 3 * (4 * Real.pi / 3) / (4 * Real.sqrt 2 / (4 * Real.pi / 3))) := by
    rw [fcc_vol_ball, ENNReal.ofReal_div_of_pos hwA, ENNReal.ofReal_mul (pow_nonneg hR5 3),
      ENNReal.ofReal_pow hR5]
  have hle : ENNReal.ofReal (701 / 1000) * volume (Metric.ball (0 : E3) R) ≤
      volume (fccU ∩ Metric.ball (0 : E3) R) := by
    rw [e1]
    calc ENNReal.ofReal (701 / 1000 * (R ^ 3 * (4 * Real.pi / 3)))
        ≤ ENNReal.ofReal ((R - 5) ^ 3 * (4 * Real.pi / 3) /
            (4 * Real.sqrt 2 / (4 * Real.pi / 3))) := ENNReal.ofReal_le_ofReal hreal
      _ = volume (Metric.ball (0 : E3) (R - 5)) /
            ENNReal.ofReal (4 * Real.sqrt 2 / (4 * Real.pi / 3)) := e2.symm
      _ ≤ volume (fccU ∩ Metric.ball (0 : E3) R) := hfin
  have hB0 : volume (Metric.ball (0 : E3) R) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E3) (by linarith)).ne'
  have hBt : volume (Metric.ball (0 : E3) R) ≠ ⊤ := measure_ball_lt_top.ne
  exact (ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBt)).2 hle

lemma fcc_density : ENNReal.ofReal (701 / 1000) ≤ upperDensity fccU := by
  unfold upperDensity
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently
      (Filter.eventually_atTop.2 ⟨5000, fun R hR => fcc_ratio_bound R hR⟩))

lemma fcc_ball_lt :
    ENNReal.ofReal (7 / 10) < packingDensity (Metric.closedBall (0 : E3) 1) := by
  calc ENNReal.ofReal (7 / 10) < ENNReal.ofReal (701 / 1000) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    _ ≤ upperDensity fccU := fcc_density
    _ ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
        unfold packingDensity
        exact le_iSup₂_of_le
          (f := fun (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3))
            (_ : IsPacking (Metric.closedBall (0 : E3) 1) P) =>
              upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2))
          fccP fcc_isPacking le_rfl

theorem main : Hypothesis → Result := by
  intro hH K hK
  have h := lt_of_lt_of_le fcc_ball_lt (hH K hK)
  unfold packingDensity at h
  obtain ⟨P, hP⟩ := lt_iSup_iff.1 h
  obtain ⟨hPack, hPd⟩ := lt_iSup_iff.1 hP
  exact ⟨P, hPack, hPd⟩
