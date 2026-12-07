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
/-- Probability that no true-vacuum bubble nucleates in a four-volume `T^4` (yr^4). -/
def noBubbleProb (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- The potential is not convex; survival over a four-volume exceeding our past light cone
has probability above `1 - 10^(-510)` but below 1; and within `(10^141 yr)^4` decay is
more than 99.99% certain. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  1 - 1 / (10 : ℝ) ^ 510 < noBubbleProb w (2 * 10 ^ 10) ∧
  noBubbleProb w (2 * 10 ^ 10) < 1 ∧
  noBubbleProb w (10 ^ 141) < 1 / (10 : ℝ) ^ 4

-- @@ Proof
set_option maxRecDepth 20000

lemma survival_of_bound (x y r E : ℝ) (hy : y ≤ 1) (hx : x = y * r) (hr0 : 0 ≤ r)
    (hrE : r < E) : 1 - E < Real.exp (-x) := by
  have h1 : y * r ≤ r := mul_le_of_le_one_left hr0 hy
  have h2 := Real.add_one_le_exp (-x)
  linarith

lemma risk_pos (x : ℝ) (hx : 0 < x) : Real.exp (-x) < 1 := by
  have h : -x < 0 := by linarith
  have := Real.exp_lt_exp.mpr h
  rwa [Real.exp_zero] at this

lemma decay_of_bound (y z m : ℝ) (hz : 1 ≤ z) (hy : y = z * m) (hm : 0 < m) :
    Real.exp (-y) < 1 / m := by
  have h1 : m ≤ z * m := le_mul_of_one_le_left hm.le hz
  have h2 := Real.add_one_le_exp y
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt hm (by linarith)

lemma rescale (b : ℝ) (hb : b ≠ 0) :
    (2 * b ^ 10) ^ 4 = (b ^ 138) ^ 4 * (16 / b ^ 512) := by
  rw [eq_comm, mul_div_assoc', div_eq_iff (pow_ne_zero _ hb)]
  ring

lemma ratio_small_gen (b : ℝ) (hb : 4 < b) : 16 / b ^ 512 < 1 / b ^ 510 := by
  have hb2 : 16 < b ^ 2 := by nlinarith
  have hb0 : 0 < b := lt_trans (by norm_num) hb
  have h510 : 0 < b ^ 510 := pow_pos hb0 _
  have h512 : 0 < b ^ 512 := pow_pos hb0 _
  rw [div_lt_div_iff₀ h512 h510]
  have e : b ^ 512 = b ^ 510 * b ^ 2 := by ring
  rw [e]
  calc 16 * b ^ 510 < b ^ 2 * b ^ 510 := mul_lt_mul_of_pos_right hb2 h510
    _ = 1 * (b ^ 510 * b ^ 2) := by ring

lemma core (b Γ τ : ℝ) (hb : 4 < b) (hΓ : 0 < Γ) (hτ : 0 < τ)
    (hΓτ : Γ * τ ^ 4 = 1) (hlo : b ^ 138 ≤ τ) (hhi : τ ≤ b ^ 140) :
    1 - 1 / b ^ 510 < Real.exp (-(Γ * (2 * b ^ 10) ^ 4)) ∧
    Real.exp (-(Γ * (2 * b ^ 10) ^ 4)) < 1 ∧
    Real.exp (-(Γ * (b ^ 141) ^ 4)) < 1 / b ^ 4 := by
  have hb0 : 0 < b := lt_trans (by norm_num) hb
  have h138 : 0 ≤ b ^ 138 := (pow_pos hb0 _).le
  have hlo4 : (b ^ 138) ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ h138 hlo 4
  have hhi4 : τ ^ 4 ≤ (b ^ 140) ^ 4 := pow_le_pow_left₀ hτ.le hhi 4
  have hup : Γ * (b ^ 138) ^ 4 ≤ 1 := by
    calc Γ * (b ^ 138) ^ 4 ≤ Γ * τ ^ 4 := mul_le_mul_of_nonneg_left hlo4 hΓ.le
      _ = 1 := hΓτ
  have hdn : 1 ≤ Γ * (b ^ 140) ^ 4 := by
    calc (1 : ℝ) = Γ * τ ^ 4 := hΓτ.symm
      _ ≤ Γ * (b ^ 140) ^ 4 := mul_le_mul_of_nonneg_left hhi4 hΓ.le
  have hx : Γ * (2 * b ^ 10) ^ 4 = Γ * (b ^ 138) ^ 4 * (16 / b ^ 512) := by
    rw [mul_assoc, rescale b hb0.ne']
  have hy : Γ * (b ^ 141) ^ 4 = Γ * (b ^ 140) ^ 4 * b ^ 4 := by ring
  have hr0 : 0 ≤ 16 / b ^ 512 := (div_pos (by norm_num) (pow_pos hb0 _)).le
  have hpos : 0 < Γ * (2 * b ^ 10) ^ 4 :=
    mul_pos hΓ (pow_pos (mul_pos (by norm_num) (pow_pos hb0 10)) 4)
  refine ⟨?_, ?_, ?_⟩
  · exact survival_of_bound _ _ _ _ hup hx hr0 (ratio_small_gen b hb)
  · exact risk_pos _ hpos
  · exact decay_of_bound _ _ _ hdn hy (pow_pos hb0 4)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨⟨φ, hφ⟩, hΓ, _, τ, hτ, hΓτ, hlo, hhi⟩ := hH
  have hc := core 10 w.Γ τ (by norm_num) hΓ hτ hΓτ hlo hhi
  unfold Result noBubbleProb
  refine ⟨?_, hc.1, hc.2.1, hc.2.2⟩
  intro hconv
  have hmin := IsMinOn.of_isLocalMin_of_convex_univ w.v_localMin hconv φ
  exact absurd hmin (not_le.mpr hφ)

/-- A world with a metastable-looking potential but no tunnelling (Γ = 0). -/
def frozenWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩

lemma frozen_prob (T : ℝ) : noBubbleProb frozenWorld T = 1 := by
  unfold noBubbleProb
  show Real.exp (-((0 : ℝ) * T ^ 4)) = 1
  rw [zero_mul, neg_zero, Real.exp_zero]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨frozenWorld, ?_⟩
  intro h
  have h4 := h.2.2.2
  rw [frozen_prob] at h4
  have hsmall : (1 : ℝ) / (10 : ℝ) ^ 4 < 1 := by norm_num
  exact lt_irrefl (1 : ℝ) (h4.trans hsmall)
