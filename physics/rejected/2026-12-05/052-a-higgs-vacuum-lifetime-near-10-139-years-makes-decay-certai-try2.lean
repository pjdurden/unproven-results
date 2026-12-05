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
/-- Probability that no true-vacuum bubble has nucleated in a past light-cone
four-volume `t ^ 4` (Poisson statistics with rate `Γ`). -/
def survival (w : World) (t : ℝ) : ℝ := Real.exp (-(w.Γ * t ^ 4))

/-- Decay is certain, yet the vacuum survives a googol years except with probability
at most `10^(-152)`, and the median survival time lies between `10^137` and `10^141` years. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  1 - 1 / (10 : ℝ) ^ 152 ≤ survival w ((10 : ℝ) ^ 100) ∧
  1 / 2 < survival w ((10 : ℝ) ^ 137) ∧
  survival w ((10 : ℝ) ^ 141) < 1 / 2

-- @@ Proof
lemma key (Γ τ t : ℝ) (hτ : 0 < τ) (h : Γ * τ ^ 4 = 1) : Γ * t ^ 4 = (t / τ) ^ 4 := by
  have hτ4 : τ ^ 4 ≠ 0 := by positivity
  rw [div_pow, eq_div_iff hτ4]
  calc Γ * t ^ 4 * τ ^ 4 = (Γ * τ ^ 4) * t ^ 4 := by ring
    _ = t ^ 4 := by rw [h, one_mul]

lemma boundA (Γ τ : ℝ) (hτ : 0 < τ) (h : Γ * τ ^ 4 = 1) (hlo : (10 : ℝ) ^ 138 ≤ τ) :
    Γ * ((10 : ℝ) ^ 100) ^ 4 ≤ 1 / (10 : ℝ) ^ 152 := by
  rw [key _ _ _ hτ h]
  have h1 : (10 : ℝ) ^ 100 / τ ≤ 1 / 10 ^ 38 := by
    rw [div_le_iff₀ hτ]
    have e : (1 / 10 ^ 38 : ℝ) * 10 ^ 138 = 10 ^ 100 := by norm_num
    nlinarith
  have h0 : 0 ≤ (10 : ℝ) ^ 100 / τ := by positivity
  calc ((10 : ℝ) ^ 100 / τ) ^ 4 ≤ (1 / 10 ^ 38) ^ 4 := by gcongr
    _ = 1 / (10 : ℝ) ^ 152 := by norm_num

lemma boundB (Γ τ : ℝ) (hτ : 0 < τ) (h : Γ * τ ^ 4 = 1) (hlo : (10 : ℝ) ^ 138 ≤ τ) :
    Γ * ((10 : ℝ) ^ 137) ^ 4 ≤ 1 / (10 : ℝ) ^ 4 := by
  rw [key _ _ _ hτ h]
  have h1 : (10 : ℝ) ^ 137 / τ ≤ 1 / 10 := by
    rw [div_le_iff₀ hτ]
    have e : (1 / 10 : ℝ) * 10 ^ 138 = 10 ^ 137 := by norm_num
    nlinarith
  have h0 : 0 ≤ (10 : ℝ) ^ 137 / τ := by positivity
  calc ((10 : ℝ) ^ 137 / τ) ^ 4 ≤ (1 / 10) ^ 4 := by gcongr
    _ = 1 / (10 : ℝ) ^ 4 := by norm_num

lemma boundC (Γ τ : ℝ) (hτ : 0 < τ) (h : Γ * τ ^ 4 = 1) (hhi : τ ≤ (10 : ℝ) ^ 140) :
    (10 : ℝ) ^ 4 ≤ Γ * ((10 : ℝ) ^ 141) ^ 4 := by
  rw [key _ _ _ hτ h]
  have h1 : (10 : ℝ) ≤ (10 : ℝ) ^ 141 / τ := by
    rw [le_div_iff₀ hτ]
    have e : (10 : ℝ) * 10 ^ 140 = 10 ^ 141 := by norm_num
    nlinarith
  calc (10 : ℝ) ^ 4 ≤ ((10 : ℝ) ^ 141 / τ) ^ 4 := by gcongr

lemma surv_ge (y c : ℝ) (hy : y ≤ c) : 1 - c ≤ Real.exp (-y) := by
  have := Real.add_one_le_exp (-y)
  linarith

lemma surv_half (y : ℝ) (hy : y ≤ 1 / (10 : ℝ) ^ 4) : 1 / 2 < Real.exp (-y) := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : (1 : ℝ) / 10 ^ 4 < 1 / 2 := by norm_num
  linarith

lemma surv_small (y : ℝ) (hy : (10 : ℝ) ^ 4 ≤ y) : Real.exp (-y) < 1 / 2 := by
  have hpos := Real.exp_pos (-y)
  have hprod : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]; simp
  have h10 : (10 : ℝ) ^ 4 = 10000 := by norm_num
  have hge : (10001 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hm := mul_le_mul_of_nonneg_left hge hpos.le
  linarith

lemma quartic_tendsto :
    Filter.Tendsto (fun t : ℝ => t ^ 4) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := id)
    (f₂ := fun t : ℝ => t ^ 4) ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  show t ≤ t ^ 4
  have h2 : 1 ≤ t ^ 2 := by nlinarith
  have h3 : t ≤ t ^ 2 := by nlinarith
  have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hΓ, _, τ, hτ, hΓτ, hlo, hhi⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun t : ℝ => w.Γ * t ^ 4) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hΓ quartic_tendsto
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  · unfold survival
    exact surv_ge _ _ (boundA w.Γ τ hτ hΓτ hlo)
  · unfold survival
    exact surv_half _ (boundB w.Γ τ hτ hΓτ hlo)
  · unfold survival
    exact surv_small _ (boundC w.Γ τ hτ hΓτ hhi)

def deadWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩

lemma deadWorld_Γ : deadWorld.Γ = 0 := rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨deadWorld, fun h => ?_⟩
  obtain ⟨h1, -⟩ := h
  have hs : survival deadWorld = fun _ => 1 := by
    funext t
    simp [survival, deadWorld_Γ]
  rw [hs] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at this
