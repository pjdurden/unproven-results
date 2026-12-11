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
/-- Approximate age of the Universe, in years. -/
def cosmicAge : ℝ := 14 * 10 ^ 9

def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ w.Γ * cosmicAge ^ 4 < 1 / (10 : ℝ) ^ 500

-- @@ Proof
lemma cosmicAge_nonneg : 0 ≤ cosmicAge := by
  unfold cosmicAge; norm_num

lemma cosmicAge_lt : cosmicAge < (10 : ℝ) ^ 11 := by
  unfold cosmicAge; norm_num

lemma cosmicAge_one_le : (1 : ℝ) ≤ cosmicAge := by
  unfold cosmicAge; norm_num

lemma key2 (c g τ A B E : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ A) (hg : 0 < g)
    (hB : 0 ≤ B) (hτ : B ≤ τ) (hE : 0 < E) (hAB : A ^ 4 * E < B ^ 4)
    (hgτ : g * τ ^ 4 = 1) :
    g * c ^ 4 < 1 / E := by
  rw [lt_div_iff₀ hE]
  have hc4 : c ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ hc0 hc 4
  have hτ4 : B ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ hB hτ 4
  have s1 : c ^ 4 * E ≤ A ^ 4 * E := mul_le_mul_of_nonneg_right hc4 hE.le
  have s2 : c ^ 4 * E < τ ^ 4 := lt_of_le_of_lt s1 (lt_of_lt_of_le hAB hτ4)
  have s3 : g * (c ^ 4 * E) < g * τ ^ 4 := mul_lt_mul_of_pos_left s2 hg
  calc g * c ^ 4 * E = g * (c ^ 4 * E) := by ring
    _ < g * τ ^ 4 := s3
    _ = 1 := hgτ

lemma big (g c E : ℝ) (hg : 1 ≤ g) (hc : 1 ≤ c) (hE : 1 ≤ E) :
    ¬ (g * c ^ 4 < 1 / E) := by
  intro h
  have h1 : 1 / E ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hE
  have h2 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have h3 : 1 ≤ g * c ^ 4 := one_le_mul_of_one_le_of_one_le hg h2
  linarith

lemma notResult (w : World) (hg : 1 ≤ w.Γ) : ¬ Result w := by
  intro h
  have h2 := h.2
  refine big _ _ _ hg cosmicAge_one_le ?_ h2
  exact one_le_pow₀ (by norm_num)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨⟨φ, hφ⟩, hΓ, _, τ, _, hΓτ, h138, _⟩ := hw
  refine ⟨fun hc => ?_, ?_⟩
  · have h := IsMinOn.of_isLocalMin_of_convex_univ w.v_localMin hc
    linarith [h φ]
  · refine key2 cosmicAge w.Γ τ ((10 : ℝ) ^ 11) _ _ cosmicAge_nonneg
      cosmicAge_lt.le hΓ (by positivity) h138 (by positivity) ?_ hΓτ
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    1, zero_le_one,
    fun h => (toyPot_unstable h).elim,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, notResult _ ?_⟩
  exact le_refl _
