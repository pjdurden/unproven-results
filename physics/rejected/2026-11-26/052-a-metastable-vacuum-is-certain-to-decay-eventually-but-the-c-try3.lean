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
/-- Probability that no true-vacuum bubble has nucleated in a past-light-cone
four-volume of size `T⁴` (Poisson nucleation at rate `Γ`). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Age of the universe, 1.38 × 10¹⁰ years. -/
def ageOfUniverse : ℝ := 138 * 10 ^ 8

def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  0 < 1 - survival w ageOfUniverse ∧
  1 - survival w ageOfUniverse < 1 / ((10 : ℝ) ^ 100) ^ 5

-- @@ Proof
lemma pow4_tendsto :
    Filter.Tendsto (fun T : ℝ => T ^ 4) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  show T ≤ T ^ 4
  have h3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  calc T = T * 1 := by ring
    _ ≤ T * T ^ 3 := mul_le_mul_of_nonneg_left h3 hT0
    _ = T ^ 4 := by ring

lemma survival_tendsto (w : World) (hΓ : 0 < w.Γ) :
    Filter.Tendsto (survival w) Filter.atTop (nhds 0) := by
  have h2 := pow4_tendsto.const_mul_atTop hΓ
  have h3 := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h2)
  show Filter.Tendsto (fun T : ℝ => Real.exp (-(w.Γ * T ^ 4))) Filter.atTop (nhds 0)
  exact h3

set_option maxRecDepth 8000 in
lemma key_bound_x (Γ x : ℝ) (hx : 0 < x) (hc : (138 : ℝ) ^ 4 < x ^ 20)
    (hP : Γ * (x ^ 138) ^ 4 ≤ 1) :
    Γ * (138 * x ^ 8) ^ 4 * (x ^ 100) ^ 5 < 1 := by
  have hp : 0 < x ^ 20 := pow_pos hx 20
  have hid : Γ * (138 * x ^ 8) ^ 4 * (x ^ 100) ^ 5 * x ^ 20
      = (Γ * (x ^ 138) ^ 4) * (138 : ℝ) ^ 4 := by ring
  have hc0 : (0 : ℝ) ≤ (138 : ℝ) ^ 4 := by positivity
  have h2 : (Γ * (x ^ 138) ^ 4) * (138 : ℝ) ^ 4 ≤ 1 * (138 : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right hP hc0
  by_contra h
  have h' : 1 ≤ Γ * (138 * x ^ 8) ^ 4 * (x ^ 100) ^ 5 := not_lt.mp h
  have h4 : 1 * x ^ 20 ≤ Γ * (138 * x ^ 8) ^ 4 * (x ^ 100) ^ 5 * x ^ 20 :=
    mul_le_mul_of_nonneg_right h' hp.le
  linarith

lemma lt_one_div_of (a N : ℝ) (hN : 0 < N) (h : a * N < 1) : a < 1 / N := by
  rw [lt_div_iff₀ hN]
  exact h

set_option maxRecDepth 8000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, hΓ, _, τ, _, hΓτ, hlo, _⟩
  have hAdef : ageOfUniverse = 138 * 10 ^ 8 := rfl
  have hA : 0 < ageOfUniverse := by
    rw [hAdef]
    positivity
  have hx : 0 < w.Γ * ageOfUniverse ^ 4 := mul_pos hΓ (pow_pos hA 4)
  have h4 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlo 4
  have hP : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
    calc w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ w.Γ * τ ^ 4 :=
          mul_le_mul_of_nonneg_left h4 w.Γ_nonneg
      _ = 1 := hΓτ
  have hc : (138 : ℝ) ^ 4 < (10 : ℝ) ^ 20 := by norm_num
  have hk := key_bound_x w.Γ 10 (by norm_num) hc hP
  have hsmall : w.Γ * ageOfUniverse ^ 4 * ((10 : ℝ) ^ 100) ^ 5 < 1 := by
    rw [hAdef]
    exact hk
  have hb : 1 - survival w ageOfUniverse ≤ w.Γ * ageOfUniverse ^ 4 := by
    unfold survival
    linarith [Real.add_one_le_exp (-(w.Γ * ageOfUniverse ^ 4))]
  have hN : (0 : ℝ) < ((10 : ℝ) ^ 100) ^ 5 := by positivity
  have hle : (1 - survival w ageOfUniverse) * ((10 : ℝ) ^ 100) ^ 5
      ≤ w.Γ * ageOfUniverse ^ 4 * ((10 : ℝ) ^ 100) ^ 5 :=
    mul_le_mul_of_nonneg_right hb hN.le
  refine ⟨survival_tendsto w hΓ, ?_,
    lt_one_div_of _ _ hN (lt_of_le_of_lt hle hsmall)⟩
  unfold survival
  have h := Real.exp_lt_exp.mpr (show -(w.Γ * ageOfUniverse ^ 4) < 0 by linarith)
  rw [Real.exp_zero] at h
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, hpos, _⟩
  simp [survival] at hpos
