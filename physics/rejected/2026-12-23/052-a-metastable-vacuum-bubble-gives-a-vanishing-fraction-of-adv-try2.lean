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
/-- Advance warning as a fraction of elapsed time: an observer at the distance the wall
reaches at time `T` sees the nucleation flash at time `∫₀ᵀ v` and is hit at time `T`. -/
def warningFraction (w : World) (T : ℝ) : ℝ :=
  (T - ∫ t in (0:ℝ)..T, w.wallSpeed t) / T

/-- For a continuously moving wall, the fractional advance warning tends to zero. -/
def Result (w : World) : Prop :=
  Continuous w.wallSpeed →
    Filter.Tendsto (warningFraction w) Filter.atTop (nhds 0)

-- @@ Proof
lemma wall_integral_le (w : World) (hc : Continuous w.wallSpeed) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, w.wallSpeed t) ≤ T := by
  have hi : IntervalIntegrable w.wallSpeed MeasureTheory.volume 0 T :=
    hc.intervalIntegrable 0 T
  have hk : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hT hi hk
    (fun t _ => (w.wall_subluminal t).le)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma wall_integral_bound (w : World) (hc : Continuous w.wallSpeed)
    {T0 T e : ℝ} (h0 : 0 ≤ T0) (hT : T0 ≤ T) (he : 0 ≤ e)
    (hfar : ∀ t, T0 ≤ t → 1 - e ≤ w.wallSpeed t) :
    T - (∫ t in (0:ℝ)..T, w.wallSpeed t) ≤ T0 + e * T := by
  have hi : ∀ a b : ℝ, IntervalIntegrable w.wallSpeed MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hsplit : (∫ t in (0:ℝ)..T0, w.wallSpeed t) + (∫ t in T0..T, w.wallSpeed t)
      = ∫ t in (0:ℝ)..T, w.wallSpeed t :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 T0) (hi T0 T)
  have h1 : 0 ≤ ∫ t in (0:ℝ)..T0, w.wallSpeed t :=
    intervalIntegral.integral_nonneg h0 (fun t _ => w.wall_nonneg t)
  have hk : IntervalIntegrable (fun _ : ℝ => (1 - e : ℝ)) MeasureTheory.volume T0 T :=
    intervalIntegrable_const
  have h2 := intervalIntegral.integral_mono_on hT hk (hi T0 T) (fun t ht => hfar t ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h2' : (T - T0) * (1 - e) ≤ ∫ t in T0..T, w.wallSpeed t := h2
  rw [← hsplit]
  nlinarith [mul_nonneg he h0]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Result
  intro hc
  obtain ⟨_, _, hwall, _⟩ := hH
  rw [Metric.tendsto_atTop] at hwall ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hwall (ε / 2) (half_pos hε)
  set T0 := max N 0 with hT0def
  refine ⟨max (T0 + 1) (4 * T0 / ε + 1), fun T hT => ?_⟩
  have hT1 : T0 + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 4 * T0 / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 ≤ T0 := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hT0T : T0 ≤ T := by linarith
  have hfar : ∀ t, T0 ≤ t → 1 - ε / 2 ≤ w.wallSpeed t := by
    intro t ht
    have h := hN t (le_trans (le_max_left _ _) ht)
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hup := wall_integral_bound w hc hT0 hT0T (half_pos hε).le hfar
  have hlow := wall_integral_le w hc hTpos.le
  have h4 : 4 * T0 / ε < T := by linarith
  rw [div_lt_iff₀ hε] at h4
  rw [Real.dist_eq, sub_zero]
  unfold warningFraction
  have hnn : 0 ≤ T - ∫ t in (0:ℝ)..T, w.wallSpeed t := by linarith
  rw [abs_of_nonneg (div_nonneg hnn hTpos.le), div_lt_iff₀ hTpos]
  nlinarith [mul_pos hε hTpos]

def halfWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl, fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩

lemma halfWorld_fraction :
    Filter.Tendsto (warningFraction halfWorld) Filter.atTop (nhds (1 / 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [warningFraction, halfWorld, intervalIntegral.integral_const, smul_eq_mul]
  rw [eq_div_iff hT.ne']
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨halfWorld, fun h => ?_⟩
  have h0 := h (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ)))
  have := tendsto_nhds_unique h0 halfWorld_fraction
  norm_num at this
