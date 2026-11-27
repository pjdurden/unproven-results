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
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 ≤ 1

-- @@ Proof
lemma not_convex_of_false_vacuum (V : ℝ → ℝ) (v φ : ℝ) (hmin : IsLocalMin V v)
    (hlow : V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = φ - v := ⟨_, rfl⟩
  have hdpos : 0 ≤ |d| := abs_nonneg d
  have hden : 0 < 2 * (|d| + ε) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * (|d| + ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hε hden
  have htd : t * (|d| + ε) = ε / 2 := by
    rw [ht, div_mul_eq_mul_div, div_eq_div_iff hden.ne' two_ne_zero]
    ring
  have htd' : t * |d| + t * ε = ε / 2 := by rw [← mul_add]; exact htd
  have hte : 0 < t * ε := mul_pos ht0 hε
  have htdn : 0 ≤ t * |d| := mul_nonneg ht0.le hdpos
  have ht1 : t < 1 := by nlinarith
  have hdist : dist (v + t * d) v < ε := by
    rw [Real.dist_eq, show v + t * d - v = t * d by ring, abs_mul, abs_of_pos ht0]
    linarith
  have hloc : V v ≤ V (v + t * d) := hball hdist
  have hconv := hc.2 (Set.mem_univ v) (Set.mem_univ φ) (sub_nonneg.mpr ht1.le) ht0.le
    (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconv
  have heq : (1 - t) * v + t * φ = v + t * d := by rw [hd]; ring
  rw [heq] at hconv
  have hm : t * V φ < t * V v := mul_lt_mul_of_pos_left hlow ht0
  linarith

lemma pow_bound : ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ 138) ^ 4 := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨⟨φ, hφ⟩, hΓ, _, τ, hτ, hΓτ, hlo, _⟩
  refine ⟨not_convex_of_false_vacuum w.V w.v φ w.v_localMin hφ, ?_⟩
  have h1 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 := by gcongr
  calc w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500
        = w.Γ * (((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500) := by ring
    _ ≤ w.Γ * τ ^ 4 := mul_le_mul_of_nonneg_left (pow_bound.trans h1) hΓ.le
    _ = 1 := hΓτ

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => (0 : ℝ), 1, one_pos, isLocalMin_const,
    0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => zero_lt_one⟩, ?_⟩
  intro h
  exact h.1 (convexOn_const (0 : ℝ) convex_univ)
