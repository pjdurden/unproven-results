-- @@ Hyp
/-- A world: the Standard-Model effective Higgs potential, extrapolated with **no new
physics** up to high scales, together with the vacuum-decay data built from it.
Units: `c = 1`, times in years, lengths in light-years. The decay rate `Γ` is the
tunnelling rate per unit four-volume, in yr⁻⁴. -/
structure World : Type where
  /-- SM renormalisation-group-improved effective potential as a function of the Higgs field value. -/
  V : ℝ → ℝ
  /-- Our (electroweak) vacuum expectation value. -/
  v : ℝ
  v_pos : 0 < v
  /-- Modelling assumption: our vacuum is at least a local minimum (it is classically stable). -/
  v_localMin : IsLocalMin V v
  /-- Bubble-nucleation (tunnelling) rate per unit four-volume, in yr⁻⁴. -/
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  /-- Modelling assumption: if our vacuum is the global minimum, nothing exists to tunnel into. -/
  stable_noDecay : (∀ φ, V v ≤ V φ) → Γ = 0
  /-- Speed of a nucleated true-vacuum bubble wall as a function of time since nucleation (units of c). -/
  wallSpeed : ℝ → ℝ
  wall_nonneg : ∀ t, 0 ≤ wallSpeed t
  /-- Causality: the wall is always subluminal. -/
  wall_subluminal : ∀ t, wallSpeed t < 1

/-- The claim (Andreassen–Frost–Schwartz 2017): the electroweak vacuum is metastable,
i.e. there is a lower-energy state, it decays by tunnelling (Γ > 0), the true-vacuum
bubble wall accelerates to the speed of light, and the vacuum lifetime τ, defined by
`Γ · τ⁴ = 1` (one expected bubble in a past light-cone four-volume ~ τ⁴), is about
10^139 years, read here as within one order of magnitude. -/
def Hypothesis (w : World) : Prop :=
  (∃ φ : ℝ, w.V φ < w.V w.v) ∧
  0 < w.Γ ∧
  Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1) ∧
  ∃ τ : ℝ, 0 < τ ∧ w.Γ * τ ^ 4 = 1 ∧ (10 : ℝ) ^ 138 ≤ τ ∧ τ ≤ (10 : ℝ) ^ 140

lemma toyPot_localMin :
    IsLocalMin (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) 1 := by
  unfold IsLocalMin IsMinFilter
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h := abs_lt.mp hx
  have h1 : 0 < 1 - (x - 1) := by linarith
  have h2 : 0 < 1 + (x - 1) := by linarith
  show ((1 : ℝ) - 1) ^ 2 - (1 - 1) ^ 4 ≤ (x - 1) ^ 2 - (x - 1) ^ 4
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) (mul_pos h1 h2).le]

lemma toyWall_nonneg (t : ℝ) : 0 ≤ 1 - (1 + t ^ 2)⁻¹ := by
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have : (1 + t ^ 2)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_one hp]
    nlinarith [sq_nonneg t]
  linarith

lemma toyWall_lt (t : ℝ) : 1 - (1 + t ^ 2)⁻¹ < 1 := by
  have hp : (0 : ℝ) < (1 + t ^ 2)⁻¹ := by positivity
  linarith

lemma toyWall_tendsto :
    Filter.Tendsto (fun t : ℝ => 1 - (1 + t ^ 2)⁻¹) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun t : ℝ => 1 + t ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun t => show t ≤ 1 + t ^ 2 by nlinarith [sq_nonneg (2 * t - 1)])
      Filter.tendsto_id
  have h2 := tendsto_inv_atTop_zero.comp h
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  simpa [Function.comp] using h3

lemma toyPot_unstable :
    (∀ φ : ℝ, (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) 1 ≤
      (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) φ) → False := by
  intro h
  have := h 3
  norm_num at this

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    1 / ((10 : ℝ) ^ 139) ^ 4, by positivity,
    fun h => (toyPot_unstable h).elim,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  refine ⟨⟨3, by norm_num⟩, by positivity, toyWall_tendsto, (10 : ℝ) ^ 139,
    by positivity, ?_, by norm_num, by norm_num⟩
  rw [one_div_mul_cancel]
  positivity

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, hΓ, _⟩
  exact lt_irrefl _ hΓ

-- @@ Stmt
/-- Radius at time `t` of a true-vacuum bubble nucleated at time 0. -/
def bubbleRadius (w : World) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, w.wallSpeed s

def Result (w : World) : Prop :=
  (∀ a b : ℝ, IntervalIntegrable w.wallSpeed MeasureTheory.volume a b) →
    Filter.Tendsto (fun t => bubbleRadius w t / t) Filter.atTop (nhds 1)

-- @@ Proof
lemma radius_le (w : World)
    (hI : ∀ a b : ℝ, IntervalIntegrable w.wallSpeed MeasureTheory.volume a b)
    {t : ℝ} (ht : 0 ≤ t) : bubbleRadius w t ≤ t := by
  unfold bubbleRadius
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have h := intervalIntegral.integral_mono_on ht (hI 0 t) hc
    (fun x _ => (w.wall_subluminal x).le)
  simpa using h

lemma radius_ge (w : World)
    (hI : ∀ a b : ℝ, IntervalIntegrable w.wallSpeed MeasureTheory.volume a b)
    {c T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    (hc : ∀ s, T ≤ s → c ≤ w.wallSpeed s) : c * (t - T) ≤ bubbleRadius w t := by
  unfold bubbleRadius
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 T) (hI T t)]
  have h1 : 0 ≤ ∫ s in (0:ℝ)..T, w.wallSpeed s :=
    intervalIntegral.integral_nonneg hT (fun u _ => w.wall_nonneg u)
  have hcI : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume T t :=
    continuous_const.intervalIntegrable T t
  have h2 := intervalIntegral.integral_mono_on hTt hcI (hI T t)
    (fun x hx => hc x hx.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hI
  obtain ⟨_, _, hW, _⟩ := hH
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have e1 := le_max_left a 0
    have e2 := le_max_right a 0
    have e3 := max_lt ha one_pos
    obtain ⟨c, hc0, hca, hc1⟩ : ∃ c : ℝ, 0 < c ∧ a < c ∧ c < 1 :=
      ⟨(max a 0 + 1) / 2, by linarith, by linarith, by linarith⟩
    obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp (hW.eventually (lt_mem_nhds hc1))
    obtain ⟨T, hT, hcs⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ s, T ≤ s → c ≤ w.wallSpeed s :=
      ⟨max T0 0, le_max_right _ _,
        fun s hs => (hT0 s (le_trans (le_max_left _ _) hs)).le⟩
    rw [Filter.eventually_atTop]
    refine ⟨max T (c * T / (c - a) + 1), fun t ht => ?_⟩
    have hTt : T ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : c * T / (c - a) + 1 ≤ t := le_trans (le_max_right _ _) ht
    have hca' : 0 < c - a := by linarith
    have hdiv : c * T / (c - a) * (c - a) = c * T := div_mul_cancel₀ _ hca'.ne'
    have hq : 0 ≤ c * T / (c - a) := div_nonneg (mul_nonneg hc0.le hT) hca'.le
    have htpos : 0 < t := by linarith
    have hR := radius_ge w hI hT hTt hcs
    rw [lt_div_iff₀ htpos]
    nlinarith [mul_le_mul_of_nonneg_left ht2 hca'.le]
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun t ht => ?_⟩
    have htpos : 0 < t := by linarith
    rw [div_lt_iff₀ htpos]
    have := radius_le w hI htpos.le
    nlinarith

def halfWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl, fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨halfWorld, fun h => ?_⟩
  have hI : ∀ a b : ℝ, IntervalIntegrable halfWorld.wallSpeed MeasureTheory.volume a b :=
    fun a b => (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).intervalIntegrable a b
  have h1 := h hI
  have h2 : Filter.Tendsto (fun t => bubbleRadius halfWorld t / t) Filter.atTop
      (nhds (1 / 2)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
    show (1 / 2 : ℝ) = (∫ s in (0:ℝ)..t, (1 / 2 : ℝ)) / t
    rw [intervalIntegral.integral_const, smul_eq_mul, eq_div_iff ht.ne']
    ring
  have := tendsto_nhds_unique h1 h2
  norm_num at this
