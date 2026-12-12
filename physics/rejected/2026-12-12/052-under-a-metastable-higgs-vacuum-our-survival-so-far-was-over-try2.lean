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
set_option maxRecDepth 100000

/-- Four-volume of the past light cone of an observer at time `T` in flat spacetime
(`c = 1`): `∫₀ᵀ (4π/3)(T - t)³ dt = π T⁴ / 3`, in yr⁴. -/
def lightConeVolume (T : ℝ) : ℝ := Real.pi * T ^ 4 / 3

/-- Probability that no true-vacuum bubble has nucleated in the past light cone of an
observer at time `T` (Poisson statistics with rate `Γ` per unit four-volume). -/
def survivalProb (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * lightConeVolume T))

/-- Present age of the universe, 1.38 × 10¹⁰ years. -/
def universeAge : ℝ := (138 : ℝ) * (10 : ℝ) ^ (8 : ℕ)

/-- Our survival to date is overwhelmingly likely (better than 1 - 10⁻⁵⁰⁰) yet not certain,
and survival becomes impossible over long enough times. -/
def Result (w : World) : Prop :=
  1 - 1 / ((10 : ℝ) ^ (100 : ℕ)) ^ 5 < survivalProb w universeAge ∧
  survivalProb w universeAge < 1 ∧
  Filter.Tendsto (survivalProb w) Filter.atTop (nhds 0)

-- @@ Proof
set_option maxRecDepth 100000

lemma gap_gen (b : ℝ) (hb : 10 ≤ b) :
    Real.pi * (138 * b ^ (8 : ℕ)) ^ 4 / 3 * (b ^ (100 : ℕ)) ^ 5 < (b ^ (138 : ℕ)) ^ 4 := by
  have hb0 : 0 < b := by linarith
  have hX : 0 < b ^ (32 : ℕ) * (b ^ (100 : ℕ)) ^ 5 := by positivity
  have h20 : (10 : ℝ) ^ (20 : ℕ) ≤ b ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 20
  have hc : Real.pi * 138 ^ 4 / 3 < (10 : ℝ) ^ (20 : ℕ) := by
    have h0 : (0 : ℝ) ≤ 138 ^ 4 / 3 := by positivity
    have h1 := mul_le_mul_of_nonneg_right Real.pi_le_four h0
    have h2 : (4 : ℝ) * (138 ^ 4 / 3) < 10 ^ (20 : ℕ) := by norm_num
    linarith
  calc Real.pi * (138 * b ^ (8 : ℕ)) ^ 4 / 3 * (b ^ (100 : ℕ)) ^ 5
      = (Real.pi * 138 ^ 4 / 3) * (b ^ (32 : ℕ) * (b ^ (100 : ℕ)) ^ 5) := by ring
    _ < b ^ (20 : ℕ) * (b ^ (32 : ℕ) * (b ^ (100 : ℕ)) ^ 5) :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hc h20) hX
    _ = (b ^ (138 : ℕ)) ^ 4 := by ring

lemma vol_gap :
    lightConeVolume universeAge * ((10 : ℝ) ^ (100 : ℕ)) ^ 5 < ((10 : ℝ) ^ (138 : ℕ)) ^ 4 := by
  have h := gap_gen 10 le_rfl
  unfold lightConeVolume universeAge
  exact h

lemma volume_pos : 0 < lightConeVolume universeAge := by
  unfold lightConeVolume universeAge
  positivity

lemma key {Γ V T4 M E : ℝ} (hΓ : 0 < Γ) (hM : M ≤ T4) (hΓτ : Γ * T4 = 1)
    (hgap : V * E < M) (hE : 0 < E) : Γ * V < 1 / E := by
  rw [lt_div_iff₀ hE]
  have h2 : Γ * (V * E) < Γ * M := mul_lt_mul_of_pos_left hgap hΓ
  have h3 : Γ * M ≤ Γ * T4 := mul_le_mul_of_nonneg_left hM hΓ.le
  calc Γ * V * E = Γ * (V * E) := mul_assoc _ _ _
    _ < Γ * M := h2
    _ ≤ Γ * T4 := h3
    _ = 1 := hΓτ

lemma surv_bounds (x ε : ℝ) (hx : 0 < x) (hxs : x < ε) :
    1 - ε < Real.exp (-x) ∧ Real.exp (-x) < 1 := by
  refine ⟨?_, ?_⟩
  · have := Real.add_one_le_exp (-x)
    linarith
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hpos, _, τ, _, hΓτ, hlo, _⟩ := h
  have hV : 0 < lightConeVolume universeAge := volume_pos
  have hgap : lightConeVolume universeAge * ((10 : ℝ) ^ (100 : ℕ)) ^ 5
      < ((10 : ℝ) ^ (138 : ℕ)) ^ 4 := vol_gap
  have hτ4 : ((10 : ℝ) ^ (138 : ℕ)) ^ 4 ≤ τ ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlo 4
  have hE : (0 : ℝ) < ((10 : ℝ) ^ (100 : ℕ)) ^ 5 := by positivity
  have hxs : w.Γ * lightConeVolume universeAge < 1 / ((10 : ℝ) ^ (100 : ℕ)) ^ 5 :=
    key hpos hτ4 hΓτ hgap hE
  have hx : 0 < w.Γ * lightConeVolume universeAge := mul_pos hpos hV
  obtain ⟨hA, hB⟩ := surv_bounds _ _ hx hxs
  unfold Result
  refine ⟨?_, ?_, ?_⟩
  · exact hA
  · exact hB
  · have h1 : Filter.Tendsto (fun T : ℝ => T ^ 4) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hc : 0 < w.Γ * Real.pi / 3 := div_pos (mul_pos hpos Real.pi_pos) (by norm_num)
    have h3 := Filter.Tendsto.const_mul_atTop hc h1
    have h4 : Filter.Tendsto (fun T : ℝ => w.Γ * lightConeVolume T)
        Filter.atTop Filter.atTop := by
      convert h3 using 1
      funext T
      unfold lightConeVolume
      ring
    have h5 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h4
    show Filter.Tendsto (fun T => Real.exp (-(w.Γ * lightConeVolume T))) Filter.atTop (nhds 0)
    exact h5

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  intro hR
  obtain ⟨_, h, _⟩ := hR
  change Real.exp (-((0 : ℝ) * lightConeVolume universeAge)) < 1 at h
  rw [zero_mul, neg_zero, Real.exp_zero] at h
  exact lt_irrefl _ h
