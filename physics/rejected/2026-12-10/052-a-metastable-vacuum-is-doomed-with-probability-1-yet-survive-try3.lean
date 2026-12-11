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
/-- Poisson probability that no true-vacuum bubble nucleated in a four-volume `T^4`. -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Lorentz factor of the bubble wall at time `t` after nucleation. -/
def wallGamma (w : World) (t : ℝ) : ℝ := 1 / Real.sqrt (1 - w.wallSpeed t ^ 2)

/-- Age of the Universe, 1.4 × 10^10 years. -/
def cosmicAge : ℝ := 14 * 10 ^ 9

def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  1 - 1 / (10 : ℝ) ^ 500 ≤ survival w cosmicAge ∧
  Filter.Tendsto (wallGamma w) Filter.atTop Filter.atTop

-- @@ Proof
lemma survival_tendsto (w : World) (hΓ : 0 < w.Γ) :
    Filter.Tendsto (survival w) Filter.atTop (nhds 0) := by
  have h4 : Filter.Tendsto (fun T : ℝ => T ^ 4) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have h5 : Filter.Tendsto (fun T : ℝ => w.Γ * T ^ 4) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hΓ h4
  have h6 : Filter.Tendsto (fun T : ℝ => -(w.Γ * T ^ 4)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h5
  show Filter.Tendsto (fun T : ℝ => Real.exp (-(w.Γ * T ^ 4))) Filter.atTop (nhds 0)
  exact Real.tendsto_exp_atBot.comp h6

lemma gamma_small (w : World) (τ : ℝ) (h1 : w.Γ * τ ^ 4 = 1)
    (h2 : (10 : ℝ) ^ 138 ≤ τ) : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
  have h3 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 := by gcongr
  calc w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ w.Γ * τ ^ 4 :=
        mul_le_mul_of_nonneg_left h3 w.Γ_nonneg
    _ = 1 := h1

lemma age_bound :
    (14 * 10 ^ 9 : ℝ) ^ 4 * (10 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ 138) ^ 4 := by
  have e1 : (14 * 10 ^ 9 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 41 := by norm_num
  have e2 : (10 : ℝ) ^ 41 * (10 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ 138) ^ 4 := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_right e1 (by positivity)) e2

lemma survival_age (w : World) (hs : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1) :
    1 - 1 / (10 : ℝ) ^ 500 ≤ survival w cosmicAge := by
  show 1 - 1 / (10 : ℝ) ^ 500 ≤ Real.exp (-(w.Γ * (14 * 10 ^ 9 : ℝ) ^ 4))
  have hx : w.Γ * (14 * 10 ^ 9 : ℝ) ^ 4 ≤ 1 / (10 : ℝ) ^ 500 := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left age_bound w.Γ_nonneg) hs
  have he := Real.add_one_le_exp (-(w.Γ * (14 * 10 ^ 9 : ℝ) ^ 4))
  generalize w.Γ * (14 * 10 ^ 9 : ℝ) ^ 4 = X at hx he ⊢
  generalize (1 : ℝ) / (10 : ℝ) ^ 500 = E at hx ⊢
  linarith

lemma wallGamma_tendsto (w : World)
    (hs : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    Filter.Tendsto (wallGamma w) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun t => 1 - w.wallSpeed t ^ 2) Filter.atTop
      (nhds (1 - (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (hs.pow 2)
  have h2 : Filter.Tendsto (fun t => Real.sqrt (1 - w.wallSpeed t ^ 2)) Filter.atTop
      (nhds (Real.sqrt (1 - (1 : ℝ) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp h1
  have h0 : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
  rw [h0] at h2
  have hpos : ∀ t, 0 < Real.sqrt (1 - w.wallSpeed t ^ 2) := by
    intro t
    apply Real.sqrt_pos.2
    have a := w.wall_nonneg t
    have b := w.wall_subluminal t
    nlinarith
  rw [Filter.tendsto_atTop]
  intro M
  have hε : (0 : ℝ) < 1 / (|M| + 1) := by positivity
  filter_upwards [h2.eventually_lt_const hε] with t ht
  have hg := hpos t
  unfold wallGamma
  rw [le_div_iff₀ hg]
  have hM : M ≤ |M| := le_abs_self M
  have hA : 0 ≤ |M| := abs_nonneg M
  rw [lt_div_iff₀ (by positivity)] at ht
  nlinarith [mul_le_mul_of_nonneg_right hM hg.le]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hΓ, hwall, τ, _, h1, h2, _⟩ := h
  exact ⟨survival_tendsto w hΓ, survival_age w (gamma_small w τ h1 h2),
    wallGamma_tendsto w hwall⟩

def deadWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩

lemma deadWorld_survival : survival deadWorld = fun _ => 1 := by
  funext T
  show Real.exp (-((0 : ℝ) * T ^ 4)) = 1
  simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨deadWorld, ?_⟩
  rintro ⟨h, _, _⟩
  rw [deadWorld_survival] at h
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h
  norm_num at this
