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
/-- Lorentz factor of a wall moving at speed `u` (units of c). -/
def lorentz (u : ℝ) : ℝ := 1 / Real.sqrt (1 - u ^ 2)

/-- The bubble wall has no terminal speed (every speed is later strictly exceeded), and
its Lorentz factor exceeds every bound at arbitrarily late times. -/
def Result (w : World) : Prop :=
  (∀ t : ℝ, ∃ s : ℝ, t < s ∧ w.wallSpeed t < w.wallSpeed s) ∧
  (∀ M T : ℝ, ∃ t : ℝ, T ≤ t ∧ M < lorentz (w.wallSpeed t))

-- @@ Proof
lemma wall_eventually_close (w : World)
    (h : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ t, T ≤ t ∧ 1 - ε < w.wallSpeed t := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨max N T, le_max_right _ _, ?_⟩
  have h1 := hN (max N T) (le_max_left _ _)
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.mp h1).1
  linarith

lemma lorentz_big (u M : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (hM : 1 ≤ M)
    (hclose : 1 - 1 / (2 * M ^ 2) < u) : M < lorentz u := by
  unfold lorentz
  have hK : 0 < 2 * M ^ 2 := by positivity
  have hgap : (1 - u) * (2 * M ^ 2) < 1 := by
    have : 1 - u < 1 / (2 * M ^ 2) := by linarith
    exact (lt_div_iff₀ hK).mp this
  have huu : u * u < 1 * 1 := mul_self_lt_mul_self hu0 hu1
  have ha_pos : 0 < 1 - u ^ 2 := by nlinarith
  have ha_le : 1 - u ^ 2 ≤ 2 * (1 - u) := by nlinarith [sq_nonneg (u - 1)]
  have hMa : M ^ 2 * (1 - u ^ 2) < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left ha_le (sq_nonneg M)]
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr ha_pos
  have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt ha_pos.le
  rw [lt_div_iff₀ hs]
  by_contra hc
  push_neg at hc
  have hsq : 1 ≤ (M * Real.sqrt (1 - u ^ 2)) ^ 2 := by nlinarith
  have heq : (M * Real.sqrt (1 - u ^ 2)) ^ 2 = M ^ 2 * (1 - u ^ 2) := by
    rw [mul_pow, hs2]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  have hwall : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1) := hw.2.2.1
  refine ⟨fun t => ?_, fun M T => ?_⟩
  · have hε : 0 < 1 - w.wallSpeed t := by linarith [w.wall_subluminal t]
    obtain ⟨s, hs, hv⟩ := wall_eventually_close w hwall hε (t + 1)
    exact ⟨s, by linarith, by linarith⟩
  · have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    have hpos : 0 < max M 1 := by linarith
    have hε : 0 < 1 / (2 * (max M 1) ^ 2) :=
      div_pos one_pos (mul_pos two_pos (pow_pos hpos 2))
    obtain ⟨t, ht, hv⟩ := wall_eventually_close w hwall hε T
    exact ⟨t, ht, lt_of_le_of_lt (le_max_left _ _)
      (lorentz_big _ _ (w.wall_nonneg t) (w.wall_subluminal t) hM1 hv)⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => zero_lt_one⟩, ?_⟩
  rintro ⟨h, _⟩
  obtain ⟨s, _, hs⟩ := h 0
  exact lt_irrefl _ hs
