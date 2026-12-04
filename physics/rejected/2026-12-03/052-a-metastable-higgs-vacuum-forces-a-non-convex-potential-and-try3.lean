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
/-- (i) The Higgs effective potential is not convex, and (ii) the expected number of
true-vacuum bubbles nucleated in a past light-cone four-volume `T⁴`, with `T = 14 × 10⁹`
years (a rounded-up age of the universe), is below `10⁻⁵⁰⁰`. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ w.Γ * ((14 : ℝ) * 10 ^ 9) ^ 4 < 1 / (10 : ℝ) ^ 500

-- @@ Proof
lemma not_convex_of_lower (V : ℝ → ℝ) (v : ℝ) (hl : IsLocalMin V v)
    (h : ∃ φ, V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hc
  obtain ⟨φ, hφ⟩ := h
  have hl' : ∀ᶠ y in nhds v, V v ≤ V y := hl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hl'
  have hdpos : (0 : ℝ) < |φ - v| + 1 := by positivity
  have hd0 : (|φ - v| + 1 : ℝ) ≠ 0 := hdpos.ne'
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ε / (2 * (|φ - v| + 1)) :=
    ⟨min (1 / 2) (ε / (2 * (|φ - v| + 1))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  have hconv := hc.2 (Set.mem_univ v) (Set.mem_univ φ)
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconv
  have hdist : dist ((1 - t) * v + t * φ) v < ε := by
    rw [Real.dist_eq]
    have e : (1 - t) * v + t * φ - v = t * (φ - v) := by ring
    rw [e, abs_mul, abs_of_pos ht0]
    have h1 : |φ - v| < |φ - v| + 1 := by linarith
    have h2 : t * (|φ - v| + 1) ≤ ε / 2 := by
      calc t * (|φ - v| + 1) ≤ ε / (2 * (|φ - v| + 1)) * (|φ - v| + 1) :=
            mul_le_mul_of_nonneg_right ht2 hdpos.le
        _ = ε / 2 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd0]
    have h3 : t * |φ - v| < t * (|φ - v| + 1) := mul_lt_mul_of_pos_left h1 ht0
    linarith
  have hge := hball hdist
  nlinarith [mul_pos ht0 (sub_pos.mpr hφ)]

lemma key_ineq (x : ℝ) (hx : 10 ≤ x) : (14 * x ^ 9) ^ 4 * x ^ 500 < (x ^ 138) ^ 4 := by
  have hx1 : 1 ≤ x := by linarith
  have h5 : (10 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  have h16 : x ^ 5 ≤ x ^ 16 := pow_le_pow_right₀ hx1 (by norm_num)
  have hc : (38416 : ℝ) < x ^ 16 := by
    norm_num at h5
    linarith
  have hpos : 0 < x ^ 536 := by positivity
  have e1 : (14 * x ^ 9) ^ 4 * x ^ 500 = 38416 * x ^ 536 := by ring
  have e2 : (x ^ 138) ^ 4 = x ^ 16 * x ^ 536 := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hc hpos

lemma bubble_bound (Γ τ x : ℝ) (hx : 10 ≤ x) (hΓ : 0 < Γ) (hΓτ : Γ * τ ^ 4 = 1)
    (hlo : x ^ 138 ≤ τ) : Γ * (14 * x ^ 9) ^ 4 < 1 / x ^ 500 := by
  have hxp : 0 < x := by linarith
  have hP : 0 < x ^ 500 := by positivity
  have h4 : (x ^ 138) ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ (by positivity) hlo 4
  have hk := key_ineq x hx
  rw [lt_div_iff₀ hP]
  calc Γ * (14 * x ^ 9) ^ 4 * x ^ 500 = Γ * ((14 * x ^ 9) ^ 4 * x ^ 500) := by ring
    _ < Γ * τ ^ 4 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hk h4) hΓ
    _ = 1 := hΓτ

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hlow, hΓ, _, τ, _, hΓτ, hlo, _⟩
  exact ⟨not_convex_of_lower w.V w.v w.v_localMin hlow,
    bubble_bound w.Γ τ 10 (le_refl _) hΓ hΓτ hlo⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => by norm_num⟩, ?_⟩
  rintro ⟨hnc, _⟩
  exact hnc (convexOn_const 0 convex_univ)
