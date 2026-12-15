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
/-- The closed cubical crate of side `L`. -/
def crate (L : ℝ) : Set E3 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ L}

/-- `n` congruent copies of `K` (rotated and translated, not reflected) fit in the
cubical crate of side `L` with pairwise disjoint interiors. -/
def Fits (K : Set E3) (L : ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin n → (E3 ≃ₗᵢ[ℝ] E3) × E3,
    (∀ i, LinearMap.det ((f i).1.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) ∧
    (∀ i, rigidCopy K (f i).1 (f i).2 ⊆ crate L) ∧
    Pairwise (fun i j =>
      Disjoint (interior (rigidCopy K (f i).1 (f i).2))
        (interior (rigidCopy K (f j).1 (f j).2)))

/-- If a convex body has smaller volume than the unit ball, then in every large enough
cubical crate, whenever `n ≥ 1` unit balls fit, `n + 1` copies of the body fit. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    MeasureTheory.volume K < MeasureTheory.volume (Metric.closedBall (0 : E3) 1) →
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ n : ℕ, 0 < n →
      Fits (Metric.closedBall (0 : E3) 1) L n → Fits K L (n + 1)

-- @@ Proof
open MeasureTheory
open scoped Topology Pointwise

/-! ### Coordinates -/

def vec (a : Fin 3 → ℝ) : E3 := WithLp.toLp 2 a

lemma vec_apply (a : Fin 3 → ℝ) (i : Fin 3) : vec a i = a i := rfl

lemma addi (x y : E3) (i : Fin 3) : (x + y) i = x i + y i := by simp

lemma subi (x y : E3) (i : Fin 3) : (x - y) i = x i - y i := by simp

lemma smuli (c : ℝ) (x : E3) (i : Fin 3) : (c • x) i = c * x i := by simp

lemma coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.abs_le_sqrt
  have h : ‖x i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, sq_abs] using h

lemma norm_le_of (x : E3) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ 3 * r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  have h0 : |x 0| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 : |x 1| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  have h2 : |x 2| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h 2) 2
  have h3 : 0 ≤ r ^ 2 := sq_nonneg r
  have h4 : (3 * r) ^ 2 = 9 * r ^ 2 := by ring
  rw [h4]
  linarith

lemma coord_continuous (i : Fin 3) : Continuous (fun x : E3 => x i) := by
  fun_prop

/-! ### Cells -/

def cell (r : ℝ) (z : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (z i : ℝ) * r ≤ x i ∧ x i < ((z i : ℝ) + 1) * r}

lemma mem_cell {r : ℝ} {z : Fin 3 → ℤ} {x : E3} :
    x ∈ cell r z ↔ ∀ i, (z i : ℝ) * r ≤ x i ∧ x i < ((z i : ℝ) + 1) * r := Iff.rfl

lemma mem_crate {L : ℝ} {x : E3} : x ∈ crate L ↔ ∀ i, 0 ≤ x i ∧ x i ≤ L := Iff.rfl

lemma cell_cover {r : ℝ} (hr : 0 < r) (x : E3) : ∃ z, x ∈ cell r z := by
  refine ⟨fun i => ⌊x i / r⌋, ?_⟩
  rw [mem_cell]
  intro i
  exact ⟨(le_div_iff₀ hr).1 (Int.floor_le _), (div_lt_iff₀ hr).1 (Int.lt_floor_add_one _)⟩

lemma cell_disj {r : ℝ} (hr : 0 < r) {z w : Fin 3 → ℤ} (hne : z ≠ w) :
    Disjoint (cell r z) (cell r w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply hne
  funext i
  obtain ⟨a, b⟩ := mem_cell.1 hx i
  obtain ⟨c, d⟩ := mem_cell.1 hy i
  have h1 : (z i : ℝ) < (w i : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt a d) hr.le
  have h2 : (w i : ℝ) < (z i : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt c b) hr.le
  have h1' : z i < w i + 1 := by exact_mod_cast h1
  have h2' : w i < z i + 1 := by exact_mod_cast h2
  omega

lemma cell_meas (r : ℝ) (z : Fin 3 → ℤ) : MeasurableSet (cell r z) := by
  have h : cell r z = ⋂ i, ({x : E3 | (z i : ℝ) * r ≤ x i} ∩
      {x : E3 | x i < ((z i : ℝ) + 1) * r}) := by
    ext x
    simp only [cell, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact (isClosed_le continuous_const (coord_continuous i)).measurableSet.inter
    (isOpen_lt (coord_continuous i) continuous_const).measurableSet

lemma cell_dist {r : ℝ} (hr : 0 < r) {z : Fin 3 → ℤ} {x y : E3}
    (hx : x ∈ cell r z) (hy : y ∈ cell r z) : dist x y ≤ 3 * r := by
  rw [dist_eq_norm]
  apply norm_le_of _ _ hr.le
  intro i
  obtain ⟨a, b⟩ := mem_cell.1 hx i
  obtain ⟨c, d⟩ := mem_cell.1 hy i
  rw [subi, abs_le]
  constructor <;> linarith

lemma cell_vol (r : ℝ) (z : Fin 3 → ℤ) : volume (cell r z) = volume (cell r 0) := by
  have h : cell r z = (fun x : E3 => x + vec (fun i => -((z i : ℝ) * r))) ⁻¹' cell r 0 := by
    ext x
    simp only [cell, Set.mem_preimage, Set.mem_setOf_eq, addi, vec_apply, Pi.zero_apply,
      Int.cast_zero]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [h, measure_preimage_add_right]

lemma cell_scale {r : ℝ} (hr : 0 < r) :
    volume (cell r 0) = ENNReal.ofReal (r ^ 3) * volume (cell 1 0) := by
  have h : cell r 0 = r • cell 1 0 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [cell, Set.mem_setOf_eq, smuli, Pi.zero_apply, Int.cast_zero]
    refine forall_congr' fun i => ?_
    have hi : 0 < r⁻¹ := inv_pos.2 hr
    constructor
    · rintro ⟨a, b⟩
      constructor
      · have h1 : 0 ≤ r⁻¹ * x i := mul_nonneg hi.le (by linarith)
        linarith
      · have h1 : r⁻¹ * x i < r⁻¹ * r := mul_lt_mul_of_pos_left (by linarith) hi
        rw [inv_mul_cancel₀ hr.ne'] at h1
        linarith
    · rintro ⟨a, b⟩
      have h1 : 0 ≤ r * (r⁻¹ * x i) := mul_nonneg hr.le (by linarith)
      have h2 : r * (r⁻¹ * x i) < r * 1 := mul_lt_mul_of_pos_left (by linarith) hr
      rw [mul_inv_cancel_left₀ hr.ne'] at h1 h2
      constructor <;> linarith
  have hf : Module.finrank ℝ E3 = 3 := by simp
  rw [h, Measure.addHaar_smul, hf, abs_of_pos (pow_pos hr 3)]

lemma unit_cell_ne_top : volume (cell 1 0) ≠ ⊤ := by
  have h0 : (0 : E3) ∈ cell 1 0 := by
    rw [mem_cell]
    intro i
    simp
  have h : cell 1 0 ⊆ Metric.closedBall (0 : E3) 3 := by
    intro x hx
    rw [Metric.mem_closedBall]
    have := cell_dist one_pos hx h0
    linarith
  exact (lt_of_le_of_lt (measure_mono h) measure_closedBall_lt_top).ne

lemma unit_cell_ne_zero : volume (cell 1 0) ≠ 0 := by
  intro h
  have h1 : volume (⋃ z, cell 1 z) = 0 :=
    measure_iUnion_null fun z => by rw [cell_vol, h]
  have h2 : volume (Metric.ball (0 : E3) 1) = 0 :=
    measure_mono_null (fun x _ => Set.mem_iUnion.2 (cell_cover one_pos x)) h1
  exact (Metric.measure_ball_pos volume (0 : E3) one_pos).ne' h2

lemma cell_ne_zero {r : ℝ} (hr : 0 < r) : volume (cell r 0) ≠ 0 := by
  rw [cell_scale hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hr 3)).ne' unit_cell_ne_zero

lemma cell_ne_top {r : ℝ} (hr : 0 < r) : volume (cell r 0) ≠ ⊤ := by
  rw [cell_scale hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top unit_cell_ne_top

/-! ### Comparing a set with the cells -/

def near (r R : ℝ) : Set (Fin 3 → ℤ) :=
  {z | (cell r z ∩ Metric.ball (0 : E3) R).Nonempty}

lemma near_cover {r : ℝ} (hr : 0 < r) (R : ℝ) {x : E3} (hx : x ∈ Metric.ball (0 : E3) R) :
    ∃ z : near r R, x ∈ cell r (z : Fin 3 → ℤ) := by
  obtain ⟨z, hz⟩ := cell_cover hr x
  exact ⟨⟨z, ⟨x, hz, hx⟩⟩, hz⟩

lemma near_sub {r : ℝ} (hr : 0 < r) (R : ℝ) (z : near r R) {x : E3}
    (hx : x ∈ cell r (z : Fin 3 → ℤ)) : x ∈ Metric.ball (0 : E3) (R + 3 * r) := by
  obtain ⟨y, hy, hyB⟩ := z.2
  rw [Metric.mem_ball] at hyB ⊢
  have h1 := cell_dist hr hx hy
  have h2 := dist_triangle x y 0
  linarith

lemma near_pd {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Pairwise (Function.onFun Disjoint fun z : near r R => cell r (z : Fin 3 → ℤ)) :=
  fun _ _ hzw => cell_disj hr (fun e => hzw (Subtype.ext e))

lemma comp_upper {r : ℝ} (hr : 0 < r) (V : Set E3) (a : ENNReal)
    (h : ∀ z, volume (V ∩ cell r z) ≤ a * volume (cell r z)) (R : ℝ) :
    volume (V ∩ Metric.ball (0 : E3) R) ≤
      a * volume (Metric.ball (0 : E3) (R + 3 * r)) := by
  calc volume (V ∩ Metric.ball (0 : E3) R)
      ≤ volume (⋃ z : near r R, V ∩ cell r (z : Fin 3 → ℤ)) := by
        apply measure_mono
        rintro x ⟨hxV, hxB⟩
        obtain ⟨z, hz⟩ := near_cover hr R hxB
        exact Set.mem_iUnion.2 ⟨z, hxV, hz⟩
    _ ≤ ∑' z : near r R, volume (V ∩ cell r (z : Fin 3 → ℤ)) := measure_iUnion_le _
    _ ≤ ∑' z : near r R, a * volume (cell r (z : Fin 3 → ℤ)) :=
        ENNReal.tsum_le_tsum fun z => h z
    _ = a * ∑' z : near r R, volume (cell r (z : Fin 3 → ℤ)) := ENNReal.tsum_mul_left
    _ = a * volume (⋃ z : near r R, cell r (z : Fin 3 → ℤ)) := by
        rw [measure_iUnion (near_pd hr R) (fun z => cell_meas r z)]
    _ ≤ a * volume (Metric.ball (0 : E3) (R + 3 * r)) := by
        refine mul_le_mul' le_rfl (measure_mono ?_)
        intro x hx
        obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hx
        exact near_sub hr R z hz

lemma comp_lower {r : ℝ} (hr : 0 < r) (V : Set E3) (hV : MeasurableSet V) (a : ENNReal)
    (h : ∀ z, a * volume (cell r z) ≤ volume (V ∩ cell r z)) (R : ℝ) :
    a * volume (Metric.ball (0 : E3) (R + -(3 * r))) ≤
      volume (V ∩ Metric.ball (0 : E3) R) := by
  calc a * volume (Metric.ball (0 : E3) (R + -(3 * r)))
      ≤ a * volume (⋃ z : near r (R + -(3 * r)), cell r (z : Fin 3 → ℤ)) := by
        refine mul_le_mul' le_rfl (measure_mono ?_)
        intro x hx
        exact Set.mem_iUnion.2 (near_cover hr _ hx)
    _ = a * ∑' z : near r (R + -(3 * r)), volume (cell r (z : Fin 3 → ℤ)) := by
        rw [measure_iUnion (near_pd hr _) (fun z => cell_meas r z)]
    _ = ∑' z : near r (R + -(3 * r)), a * volume (cell r (z : Fin 3 → ℤ)) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' z : near r (R + -(3 * r)), volume (V ∩ cell r (z : Fin 3 → ℤ)) :=
        ENNReal.tsum_le_tsum fun z => h z
    _ = volume (⋃ z : near r (R + -(3 * r)), V ∩ cell r (z : Fin 3 → ℤ)) := by
        have hd : Pairwise (Function.onFun Disjoint
            fun z : near r (R + -(3 * r)) => V ∩ cell r (z : Fin 3 → ℤ)) :=
          fun z w hzw => Disjoint.mono Set.inter_subset_right Set.inter_subset_right
            (near_pd hr _ hzw)
        rw [measure_iUnion hd (fun z => hV.inter (cell_meas r z))]
    _ ≤ volume (V ∩ Metric.ball (0 : E3) R) := by
        apply measure_mono
        intro x hx
        obtain ⟨z, hxV, hz⟩ := Set.mem_iUnion.1 hx
        refine ⟨hxV, ?_⟩
        have h1 := near_sub hr _ z hz
        rw [Metric.mem_ball] at h1 ⊢
        linarith

/-! ### Passing to the limit -/

lemma cube_tendsto (c : ℝ) :
    Filter.Tendsto (fun R : ℝ => (1 + c / R) ^ 3) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun R : ℝ => c / R) Filter.atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  have h1 : Filter.Tendsto (fun R : ℝ => (1 + c / R) ^ 3) Filter.atTop
      (𝓝 ((1 + 0) ^ 3)) := (h0.const_add 1).pow 3
  have h2 : ((1 : ℝ) + 0) ^ 3 = 1 := by norm_num
  rwa [h2] at h1

lemma ball_vol {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : E3) r) =
      ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : E3) 1) := by
  have hf : Module.finrank ℝ E3 = 3 := by simp
  have h := Measure.addHaar_ball (volume : Measure E3) (0 : E3) hr
  rw [hf] at h
  exact h

lemma ratio_tendsto (c : ℝ) :
    Filter.Tendsto (fun R : ℝ => volume (Metric.ball (0 : E3) (R + c)) /
      volume (Metric.ball (0 : E3) R)) Filter.atTop (𝓝 1) := by
  have h1 : Filter.Tendsto (fun R : ℝ => ENNReal.ofReal ((1 + c / R) ^ 3))
      Filter.atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal (cube_tendsto c)
    rwa [ENNReal.ofReal_one] at h
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (-c))] with R hR
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRc : 0 < R + c := by
    have := lt_of_le_of_lt (le_max_right 0 (-c)) hR
    linarith
  have hb0 : volume (Metric.ball (0 : E3) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E3) one_pos).ne'
  have hbt : volume (Metric.ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have key : (1 + c / R) ^ 3 = (R + c) ^ 3 / R ^ 3 := by
    rw [← div_pow, add_div, div_self hR0.ne']
  show ENNReal.ofReal ((1 + c / R) ^ 3) =
    volume (Metric.ball (0 : E3) (R + c)) / volume (Metric.ball (0 : E3) R)
  rw [key, ENNReal.ofReal_div_of_pos (pow_pos hR0 3), ball_vol hRc.le, ball_vol hR0.le,
    ENNReal.mul_div_mul_right _ _ hb0 hbt]

lemma scaled_tendsto (c : ℝ) {a : ENNReal} (ha : a ≠ ⊤) :
    Filter.Tendsto (fun R : ℝ => a * (volume (Metric.ball (0 : E3) (R + c)) /
      volume (Metric.ball (0 : E3) R))) Filter.atTop (𝓝 a) := by
  have h := ENNReal.Tendsto.const_mul (a := a) (ratio_tendsto c) (Or.inr ha)
  rwa [mul_one] at h

lemma ud_le {r : ℝ} (hr : 0 < r) (V : Set E3) (a : ENNReal) (ha : a ≠ ⊤)
    (h : ∀ z, volume (V ∩ cell r z) ≤ a * volume (cell r z)) : upperDensity V ≤ a := by
  unfold upperDensity
  have hp : ∀ R : ℝ, volume (V ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) ≤
      a * (volume (Metric.ball (0 : E3) (R + 3 * r)) / volume (Metric.ball (0 : E3) R)) := by
    intro R
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (comp_upper hr V a h R) _
  calc _ ≤ Filter.limsup (fun R : ℝ => a * (volume (Metric.ball (0 : E3) (R + 3 * r)) /
        volume (Metric.ball (0 : E3) R))) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hp)
    _ = a := (scaled_tendsto (3 * r) ha).limsup_eq

lemma le_ud {r : ℝ} (hr : 0 < r) (V : Set E3) (hV : MeasurableSet V) (a : ENNReal)
    (ha : a ≠ ⊤) (h : ∀ z, a * volume (cell r z) ≤ volume (V ∩ cell r z)) :
    a ≤ upperDensity V := by
  unfold upperDensity
  have hp : ∀ R : ℝ,
      a * (volume (Metric.ball (0 : E3) (R + -(3 * r))) / volume (Metric.ball (0 : E3) R)) ≤
      volume (V ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) := by
    intro R
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (comp_lower hr V hV a h R) _
  calc a = Filter.limsup (fun R : ℝ => a * (volume (Metric.ball (0 : E3) (R + -(3 * r))) /
        volume (Metric.ball (0 : E3) R))) Filter.atTop :=
        (scaled_tendsto (-(3 * r)) ha).limsup_eq.symm
    _ ≤ _ := Filter.limsup_le_limsup (Filter.Eventually.of_forall hp)

lemma ud_mono {U V : Set E3} (h : U ⊆ V) : upperDensity U ≤ upperDensity V := by
  unfold upperDensity
  have hp : ∀ R : ℝ, volume (U ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) ≤
      volume (V ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) := by
    intro R
    exact ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_left _ h)) _
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hp)

/-! ### Rigid copies -/

lemma copy_shift (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v w : E3) :
    rigidCopy K A (v + w) = (fun x : E3 => x + w) '' rigidCopy K A v := by
  simp only [rigidCopy, Set.image_image, add_assoc]

lemma int_shift (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v w : E3) :
    interior (rigidCopy K A (v + w)) =
      (fun x : E3 => x + w) '' interior (rigidCopy K A v) := by
  rw [copy_shift]
  exact ((Homeomorph.addRight w).image_interior _).symm

lemma disj_shift {K : Set E3} {A B : E3 ≃ₗᵢ[ℝ] E3} {v u : E3}
    (h : Disjoint (interior (rigidCopy K A v)) (interior (rigidCopy K B u))) (w : E3) :
    Disjoint (interior (rigidCopy K A (v + w))) (interior (rigidCopy K B (u + w))) := by
  rw [int_shift K A v w, int_shift K B u w]
  exact (Set.disjoint_image_iff (add_left_injective w)).2 h

lemma vol_shift (w : E3) (s : Set E3) :
    volume ((fun x : E3 => x + w) '' s) = volume s := by
  rw [Set.image_add_right, measure_preimage_add_right]

lemma vol_copy {K : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {v : E3}
    (hdet : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) :
    volume (rigidCopy K A v) = volume K := by
  have h : rigidCopy K A v =
      (fun x : E3 => x + v) '' ((A.toLinearEquiv : E3 →ₗ[ℝ] E3) '' K) := by
    rw [Set.image_image]
    rfl
  rw [h, vol_shift, Measure.addHaar_image_linearMap, hdet]
  simp

lemma convex_copy {K : Set E3} (hK : Convex ℝ K) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    Convex ℝ (rigidCopy K A v) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  show A (a • x + b • y) + v = a • (A x + v) + b • (A y + v)
  have e : A (a • x + b • y) = a • A x + b • A y := by
    rw [map_add, map_smul, map_smul]
  have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
  rw [e, smul_add, smul_add]
  calc a • A x + b • A y + v = a • A x + b • A y + (a • v + b • v) := by rw [hv]
    _ = a • A x + a • v + (b • A y + b • v) := by abel

lemma vol_int_copy {K : Set E3} (hK : Convex ℝ K) {A : E3 ≃ₗᵢ[ℝ] E3} {v : E3}
    (hdet : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) :
    volume K ≤ volume (interior (rigidCopy K A v)) := by
  have hfr : volume (frontier (rigidCopy K A v)) = 0 :=
    Convex.addHaar_frontier (μ := volume) (convex_copy hK A v)
  calc volume K = volume (rigidCopy K A v) := (vol_copy hdet).symm
    _ ≤ volume (interior (rigidCopy K A v) ∪ frontier (rigidCopy K A v)) := by
        apply measure_mono
        rw [← closure_eq_interior_union_frontier]
        exact subset_closure
    _ ≤ volume (interior (rigidCopy K A v)) + volume (frontier (rigidCopy K A v)) :=
        measure_union_le _ _
    _ = volume (interior (rigidCopy K A v)) := by rw [hfr, add_zero]

lemma copy_diam {K : Set E3} {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {A : E3 ≃ₗᵢ[ℝ] E3} {v x y : E3} (hx : x ∈ rigidCopy K A v) (hy : y ∈ rigidCopy K A v) :
    dist x y ≤ D := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  show dist (A a + v) (A b + v) ≤ D
  rw [dist_add_right, A.isometry.dist_eq]
  exact hD a ha b hb

lemma int_crate {L : ℝ} {x : E3} (hx : x ∈ interior (crate L)) (i : Fin 3) :
    0 < x i ∧ x i < L := by
  have hc : Continuous (fun t : ℝ => x + t • vec (fun _ => 1)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • vec (fun _ => 1)) ⁻¹' interior (crate L) := by
    show x + (0 : ℝ) • vec (fun _ => 1) ∈ interior (crate L)
    rw [zero_smul, add_zero]
    exact hx
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 ((isOpen_interior.preimage hc).mem_nhds h0)
  have m1 : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have m2 : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have i1 : x + (ε / 2) • vec (fun _ => 1) ∈ interior (crate L) := hsub m1
  have i2 : x + (-(ε / 2)) • vec (fun _ => 1) ∈ interior (crate L) := hsub m2
  have h1 := mem_crate.1 (interior_subset i1) i
  have h2 := mem_crate.1 (interior_subset i2) i
  rw [addi, smuli, vec_apply] at h1 h2
  constructor
  · linarith [h2.1]
  · linarith [h1.2]

/-! ### From a finite arrangement to a periodic packing -/

def sh (L : ℝ) (z : Fin 3 → ℤ) : E3 := vec (fun i => (z i : ℝ) * L)

lemma sh_apply (L : ℝ) (z : Fin 3 → ℤ) (i : Fin 3) : sh L z i = (z i : ℝ) * L := rfl

def tile {n : ℕ} (f : Fin n → (E3 ≃ₗᵢ[ℝ] E3) × E3) (L : ℝ)
    (q : Fin n × (Fin 3 → ℤ)) : (E3 ≃ₗᵢ[ℝ] E3) × E3 :=
  ((f q.1).1, (f q.1).2 + sh L q.2)

lemma fits_le {K : Set E3} (hK : IsConvexBody K) {L : ℝ} (hL : 0 < L) {n : ℕ}
    (h : Fits K L n) :
    (n : ENNReal) * volume K / volume (cell L 0) ≤ packingDensity K := by
  obtain ⟨f, hdet, hsub, hdis⟩ := h
  have hin : ∀ (i : Fin n) (z : Fin 3 → ℤ),
      interior (rigidCopy K (f i).1 ((f i).2 + sh L z)) ⊆ cell L z := by
    intro i z x hx
    rw [int_shift] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := int_crate (interior_mono (hsub i) hy)
    rw [mem_cell]
    intro j
    show (z j : ℝ) * L ≤ (y + sh L z) j ∧ (y + sh L z) j < ((z j : ℝ) + 1) * L
    rw [addi, sh_apply]
    obtain ⟨a, b⟩ := hy' j
    constructor <;> linarith
  have hsame : ∀ (i j : Fin n) (z : Fin 3 → ℤ), i ≠ j →
      Disjoint (interior (rigidCopy K (f i).1 ((f i).2 + sh L z)))
        (interior (rigidCopy K (f j).1 ((f j).2 + sh L z))) :=
    fun i j z hij => disj_shift (hdis hij) (sh L z)
  have hP : IsPacking K (Set.range (tile f L)) := by
    constructor
    · rintro _ ⟨q, rfl⟩
      exact hdet q.1
    · rintro _ ⟨⟨i, z⟩, rfl⟩ _ ⟨⟨j, w⟩, rfl⟩ hne
      show Disjoint (interior (rigidCopy K (f i).1 ((f i).2 + sh L z)))
        (interior (rigidCopy K (f j).1 ((f j).2 + sh L w)))
      by_cases hzw : z = w
      · subst hzw
        have hij : i ≠ j := by
          intro e
          subst e
          exact hne rfl
        exact hsame i j z hij
      · exact (cell_disj hL hzw).mono (hin i z) (hin j w)
  have hq0 := cell_ne_zero hL
  have hqt := cell_ne_top hL
  have hKt : volume K ≠ ⊤ := hK.2.1.measure_lt_top.ne
  have hat : (n : ENNReal) * volume K / volume (cell L 0) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hKt) hq0
  have hV : MeasurableSet
      (⋃ q : Fin n × (Fin 3 → ℤ), interior (rigidCopy K (tile f L q).1 (tile f L q).2)) :=
    (isOpen_iUnion fun _ => isOpen_interior).measurableSet
  have step1 : (n : ENNReal) * volume K / volume (cell L 0) ≤ upperDensity
      (⋃ q : Fin n × (Fin 3 → ℤ), interior (rigidCopy K (tile f L q).1 (tile f L q).2)) := by
    apply le_ud hL _ hV _ hat
    intro z
    rw [cell_vol L z, ENNReal.div_mul_cancel hq0 hqt]
    have hpd : Pairwise (Function.onFun Disjoint fun i : Fin n =>
        interior (rigidCopy K (f i).1 ((f i).2 + sh L z))) :=
      fun i j hij => hsame i j z hij
    calc (n : ENNReal) * volume K = ∑ _i : Fin n, volume K := by simp
      _ ≤ ∑ i : Fin n, volume (interior (rigidCopy K (f i).1 ((f i).2 + sh L z))) :=
          Finset.sum_le_sum fun i _ => vol_int_copy hK.1 (hdet i)
      _ = volume (⋃ i : Fin n, interior (rigidCopy K (f i).1 ((f i).2 + sh L z))) := by
          rw [measure_iUnion hpd (fun i => isOpen_interior.measurableSet), tsum_fintype]
      _ ≤ _ := by
          apply measure_mono
          intro x hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
          exact ⟨Set.mem_iUnion.2 ⟨(i, z), hi⟩, hin i z hi⟩
  have step2 : upperDensity
      (⋃ q : Fin n × (Fin 3 → ℤ), interior (rigidCopy K (tile f L q).1 (tile f L q).2)) ≤
      upperDensity (⋃ p ∈ Set.range (tile f L), rigidCopy K p.1 p.2) := by
    apply ud_mono
    intro x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion₂.2 ⟨tile f L q, ⟨q, rfl⟩, interior_subset hq⟩
  have step3 : upperDensity (⋃ p ∈ Set.range (tile f L), rigidCopy K p.1 p.2) ≤
      packingDensity K :=
    le_iSup₂ (f := fun (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K P) =>
      upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)) (Set.range (tile f L)) hP
  exact step1.trans (step2.trans step3)

/-! ### From an arbitrary packing to a finite arrangement -/

def touching (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (r : ℝ) (z : Fin 3 → ℤ) :
    Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  {p | p ∈ P ∧ (rigidCopy K p.1 p.2 ∩ cell r z).Nonempty}

lemma touching_card {K : Set E3} {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {r : ℝ} {n : ℕ} (h : ¬ Fits K (r + 2 * D) (n + 1))
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) (z : Fin 3 → ℤ)
    (t : Finset ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (ht : ∀ p ∈ t, p ∈ touching K P r z) :
    t.card ≠ n + 1 := by
  intro hc
  apply h
  have e : Fin (n + 1) ≃ t := (Finset.equivFinOfCardEq hc).symm
  have hS : ∀ i, (e i).1 ∈ P ∧
      (rigidCopy K (e i).1.1 (e i).1.2 ∩ cell r z).Nonempty := fun i => ht _ (e i).2
  refine ⟨fun i => ((e i).1.1, (e i).1.2 + vec (fun j => D - (z j : ℝ) * r)), ?_, ?_, ?_⟩
  · intro i
    have hdet := hP.1 (e i).1 (hS i).1
    exact hdet
  · intro i x hx
    have hx' : x ∈ rigidCopy K (e i).1.1
        ((e i).1.2 + vec (fun j => D - (z j : ℝ) * r)) := hx
    rw [copy_shift] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    obtain ⟨u, hu, huz⟩ := (hS i).2
    rw [mem_crate]
    intro j
    have h1 := coord_le (y - u) j
    rw [← dist_eq_norm] at h1
    have h2 := abs_le.1 (h1.trans (copy_diam hD hy hu))
    rw [subi] at h2
    obtain ⟨a, b⟩ := h2
    obtain ⟨c, d⟩ := mem_cell.1 huz j
    have e1 : x j = y j + (D - (z j : ℝ) * r) := by
      rw [← hyx]
      show (y + vec (fun j => D - (z j : ℝ) * r)) j = _
      rw [addi, vec_apply]
    rw [e1]
    constructor <;> linarith
  · intro i j hij
    exact disj_shift (hP.2 (hS i).1 (hS j).1
      (fun E => hij (e.injective (Subtype.ext E)))) _

lemma dens_le {K : Set E3} (hK : IsConvexBody K) {D : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) {r : ℝ} (hr : 0 < r) {n : ℕ}
    (h : ¬ Fits K (r + 2 * D) (n + 1)) :
    packingDensity K ≤ (n : ENNReal) * volume K / volume (cell r 0) := by
  have hq0 := cell_ne_zero hr
  have hqt := cell_ne_top hr
  have hKt : volume K ≠ ⊤ := hK.2.1.measure_lt_top.ne
  have hat : (n : ENNReal) * volume K / volume (cell r 0) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hKt) hq0
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  apply ud_le hr _ _ hat
  intro z
  rw [cell_vol r z, ENNReal.div_mul_cancel hq0 hqt]
  have hfin : (touching K P r z).Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    exact touching_card hD h hP z t (fun p hp => ht (Finset.mem_coe.2 hp)) hc
  have hcard : hfin.toFinset.card ≤ n := by
    by_contra hlt
    have hle : n + 1 ≤ hfin.toFinset.card := by omega
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq hle
    exact touching_card hD h hP z t (fun p hp => hfin.mem_toFinset.1 (ht hp)) hc
  calc volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ cell r z)
      ≤ volume (⋃ p ∈ hfin.toFinset, rigidCopy K p.1 p.2) := by
        apply measure_mono
        rintro x ⟨hx, hz⟩
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨p, hfin.mem_toFinset.2 ⟨hp, x, hxp, hz⟩, hxp⟩
    _ ≤ ∑ p ∈ hfin.toFinset, volume (rigidCopy K p.1 p.2) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _p ∈ hfin.toFinset, volume K :=
        Finset.sum_congr rfl fun p hp => vol_copy (hP.1 p (hfin.mem_toFinset.1 hp).1)
    _ = (hfin.toFinset.card : ENNReal) * volume K := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ENNReal) * volume K :=
        mul_le_mul' (by exact_mod_cast hcard) le_rfl

/-! ### Conclusion -/

lemma dens_compare {β κ q : ENNReal} {x y : ℝ} {n : ℕ} (hn : 0 < n) (hκ : κ ≠ ⊤)
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) (hx : 0 < x) (hy : 0 < y)
    (h : (n : ENNReal) * β / (ENNReal.ofReal x * q) ≤
      (n : ENNReal) * κ / (ENNReal.ofReal y * q)) :
    β.toReal * y ≤ κ.toReal * x := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (n : ENNReal) * κ / (ENNReal.ofReal y * q) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hκ)
      (mul_ne_zero (ENNReal.ofReal_pos.2 hy).ne' hq0)
  have h2 := ENNReal.toReal_mono ht h
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hy.le] at h2
  rw [div_le_div_iff₀ (mul_pos hx hq') (mul_pos hy hq')] at h2
  have h3 : ((n : ℝ) * q.toReal) * (β.toReal * y) ≤
      ((n : ℝ) * q.toReal) * (κ.toReal * x) := by
    calc ((n : ℝ) * q.toReal) * (β.toReal * y)
        = (n : ℝ) * β.toReal * (y * q.toReal) := by ring
      _ ≤ (n : ℝ) * κ.toReal * (x * q.toReal) := h2
      _ = ((n : ℝ) * q.toReal) * (κ.toReal * x) := by ring
  exact le_of_mul_le_mul_left h3 (mul_pos hn' hq')

lemma ball_body : IsConvexBody (Metric.closedBall (0 : E3) 1) :=
  ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩⟩

theorem main : Hypothesis → Result := by
  intro H K hK hvol
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hK.2.1.isBounded
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D :=
    ⟨max C 0, le_max_right _ _, fun x hx y hy => (hC hx hy).trans (le_max_left _ _)⟩
  have hKt : volume K ≠ ⊤ := hK.2.1.measure_lt_top.ne
  have hBt : volume (Metric.closedBall (0 : E3) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hkb : (volume K).toReal < (volume (Metric.closedBall (0 : E3) 1)).toReal :=
    (ENNReal.toReal_lt_toReal hKt hBt).2 hvol
  have ht := (cube_tendsto (-(2 * D))).const_mul
    (volume (Metric.closedBall (0 : E3) 1)).toReal
  rw [mul_one] at ht
  have hev := ht.eventually (lt_mem_nhds hkb)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (hev.and (Filter.eventually_gt_atTop (2 * D)))
  refine ⟨L₀, fun L hL n hn hfit => ?_⟩
  obtain ⟨hlt, hLD⟩ := hL₀ L hL
  have hLpos : 0 < L := by linarith
  have hr : 0 < L - 2 * D := by linarith
  by_contra hno
  have hno' : ¬ Fits K (L - 2 * D + 2 * D) (n + 1) := by
    have e : L - 2 * D + 2 * D = L := by ring
    rw [e]
    exact hno
  have h1 := fits_le ball_body hLpos hfit
  have h2 := H K hK
  have h3 := dens_le hK hD hr hno'
  have h4 := h1.trans (h2.trans h3)
  rw [cell_scale hLpos, cell_scale hr] at h4
  have h5 := dens_compare hn hKt unit_cell_ne_zero unit_cell_ne_top
    (pow_pos hLpos 3) (pow_pos hr 3) h4
  have e1 : (1 + -(2 * D) / L) * L = L - 2 * D := by
    have e0 : -(2 * D) / L * L = -(2 * D) := by
      field_simp
    rw [add_mul, e0]
    ring
  have e2 : (1 + -(2 * D) / L) ^ 3 * L ^ 3 = (L - 2 * D) ^ 3 := by
    rw [← mul_pow, e1]
  have h6 : (volume K).toReal * L ^ 3 <
      (volume (Metric.closedBall (0 : E3) 1)).toReal * (1 + -(2 * D) / L) ^ 3 * L ^ 3 :=
    mul_lt_mul_of_pos_right hlt (pow_pos hLpos 3)
  rw [mul_assoc, e2] at h6
  exact absurd h5 (not_le.2 h6)
