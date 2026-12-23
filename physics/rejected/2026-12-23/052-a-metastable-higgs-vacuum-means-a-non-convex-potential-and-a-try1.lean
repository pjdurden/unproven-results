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
/-- The SM Higgs potential is non-convex, and the expected number of vacuum bubbles in a
four-volume `(2·10^10 yr)^4` (larger than our past light cone) is positive yet at most `10^-500`. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  0 < w.Γ * ((2 : ℝ) * 10 ^ 10) ^ 4 ∧
  w.Γ * ((2 : ℝ) * 10 ^ 10) ^ 4 * (10 : ℝ) ^ 500 ≤ 1

-- @@ Proof
lemma not_convex_of_local_not_global {V : ℝ → ℝ} {v φ : ℝ}
    (hloc : IsLocalMin V v) (hφ : V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hconv
  have hloc' : ∀ᶠ x in nhds v, V v ≤ V x := hloc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc'
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = |φ - v| + 1 := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; positivity
  have hεd : 0 < ε / (2 * d) := div_pos hε (by linarith)
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ ε / (2 * d) :=
    ⟨min 1 (ε / (2 * d)), lt_min one_pos hεd, min_le_left _ _, min_le_right _ _⟩
  have hconvex := hconv.2 (Set.mem_univ v) (Set.mem_univ φ)
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconvex
  have hdist : dist ((1 - t) * v + t * φ) v < ε := by
    rw [Real.dist_eq]
    have h1 : (1 - t) * v + t * φ - v = t * (φ - v) := by ring
    rw [h1, abs_mul, abs_of_pos ht0]
    have h2 : t * |φ - v| ≤ ε / (2 * d) * d :=
      mul_le_mul ht2 (by linarith [hd_def]) (abs_nonneg _) hεd.le
    have h3 : ε / (2 * d) * d = ε / 2 := by
      field_simp
    linarith
  have hge := hball hdist
  nlinarith [mul_lt_mul_of_pos_left hφ ht0]

lemma key (x : ℝ) (hx : 1 ≤ x) (h16 : 16 ≤ x ^ 12) :
    (2 * x ^ 10) ^ 4 * x ^ 500 ≤ (x ^ 138) ^ 4 := by
  have hp : 0 ≤ x ^ 540 := by positivity
  have e1 : (2 * x ^ 10) ^ 4 * x ^ 500 = 16 * x ^ 540 := by ring
  have e2 : (x ^ 138) ^ 4 = x ^ 12 * x ^ 540 := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h16 hp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨⟨φ, hφ⟩, hΓ, _, τ, hτ, hΓτ, hlo, _⟩
  refine ⟨not_convex_of_local_not_global w.v_localMin hφ, mul_pos hΓ (by positivity), ?_⟩
  have h1 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 := by gcongr
  have h2 : ((2 : ℝ) * 10 ^ 10) ^ 4 * (10 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ 138) ^ 4 :=
    key 10 (by norm_num) (by norm_num)
  calc w.Γ * ((2 : ℝ) * 10 ^ 10) ^ 4 * (10 : ℝ) ^ 500
      = w.Γ * (((2 : ℝ) * 10 ^ 10) ^ 4 * (10 : ℝ) ^ 500) := by ring
    _ ≤ w.Γ * ((10 : ℝ) ^ 138) ^ 4 := mul_le_mul_of_nonneg_left h2 w.Γ_nonneg
    _ ≤ w.Γ * τ ^ 4 := mul_le_mul_of_nonneg_left h1 w.Γ_nonneg
    _ = 1 := hΓτ

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, h, _⟩
  norm_num at h
