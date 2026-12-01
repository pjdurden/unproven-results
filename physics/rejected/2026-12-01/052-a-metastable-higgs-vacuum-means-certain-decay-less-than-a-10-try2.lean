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
/-- Present cosmic age, rounded up, in years. -/
def ageYears : ℝ := 14 * 10 ^ 9

/-- Probability that no true-vacuum bubble nucleates in a four-volume `T ^ 4`
(Poisson statistics with rate `Γ`). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

def Result (w : World) : Prop :=
  (1 - 1 / (10 : ℝ) ^ 500 < survival w ageYears ∧ survival w ageYears < 1) ∧
  (∀ T : ℝ, 0 ≤ T → survival w T ≤ 1 / 2 → (10 : ℝ) ^ 137 ≤ T) ∧
  Filter.Tendsto (survival w) Filter.atTop (nhds 0)

-- @@ Proof
lemma gamma_bounds (w : World) (h : Hypothesis w) :
    0 < w.Γ ∧ w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
  obtain ⟨_, hΓ, _, τ, _, hΓτ, hlo, _⟩ := h
  refine ⟨hΓ, ?_⟩
  have h4 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 := by gcongr
  calc w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ w.Γ * τ ^ 4 := mul_le_mul_of_nonneg_left h4 hΓ.le
    _ = 1 := hΓτ

lemma pow_eq_of_exp (a b : ℕ) (h : a = b) : (10 : ℝ) ^ a = (10 : ℝ) ^ b := by
  rw [h]

lemma split1 : ((10 : ℝ) ^ 138) ^ 4 = 10 ^ 41 * 10 ^ 500 * 10 ^ 11 := by
  calc ((10 : ℝ) ^ 138) ^ 4 = (10 : ℝ) ^ (138 * 4) := (pow_mul (10 : ℝ) 138 4).symm
    _ = (10 : ℝ) ^ (41 + 500 + 11) := pow_eq_of_exp _ _ (by norm_num)
    _ = 10 ^ 41 * 10 ^ 500 * 10 ^ 11 := by rw [pow_add, pow_add]

lemma split2 : ((10 : ℝ) ^ 138) ^ 4 = ((10 : ℝ) ^ 137) ^ 4 * 10 ^ 4 := by
  calc ((10 : ℝ) ^ 138) ^ 4 = (10 : ℝ) ^ (138 * 4) := (pow_mul (10 : ℝ) 138 4).symm
    _ = (10 : ℝ) ^ (137 * 4 + 4) := pow_eq_of_exp _ _ (by norm_num)
    _ = ((10 : ℝ) ^ 137) ^ 4 * 10 ^ 4 := by rw [pow_add, pow_mul]

lemma age_generic (Γ Q a : ℝ) (hΓ : 0 < Γ) (hQ : 0 < Q)
    (hb : Γ * (10 ^ 41 * Q * 10 ^ 11) ≤ 1) (ha : a ≤ 10 ^ 41) : Γ * a < 1 / Q := by
  rw [lt_div_iff₀ hQ]
  have h1 : Γ * a * Q ≤ Γ * 10 ^ 41 * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hΓ.le) hQ.le
  have h2 : 0 < Γ * Q := mul_pos hΓ hQ
  linarith

lemma surv_lo (x Q : ℝ) (hx : x < 1 / Q) : 1 - 1 / Q < Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma half_generic (Γ M T : ℝ) (hΓ : 0 < Γ) (hb : Γ * (M ^ 4 * 10 ^ 4) ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < M) : Γ * T ^ 4 < 1 / 2 := by
  have h1 : T ^ 4 < M ^ 4 := by gcongr
  have h2 : Γ * T ^ 4 < Γ * M ^ 4 := mul_lt_mul_of_pos_left h1 hΓ
  linarith

lemma core (Γ Q M A : ℝ) (hΓ : 0 < Γ) (hQ : 0 < Q)
    (hb1 : Γ * (10 ^ 41 * Q * 10 ^ 11) ≤ 1)
    (hb2 : Γ * (M ^ 4 * 10 ^ 4) ≤ 1)
    (ha : A ^ 4 ≤ 10 ^ 41) (hA : 0 < A ^ 4) :
    (1 - 1 / Q < Real.exp (-(Γ * A ^ 4)) ∧ Real.exp (-(Γ * A ^ 4)) < 1) ∧
    (∀ T : ℝ, 0 ≤ T → Real.exp (-(Γ * T ^ 4)) ≤ 1 / 2 → M ≤ T) ∧
    Filter.Tendsto (fun T : ℝ => Real.exp (-(Γ * T ^ 4))) Filter.atTop (nhds 0) := by
  have hage : Γ * A ^ 4 < 1 / Q := age_generic Γ Q (A ^ 4) hΓ hQ hb1 ha
  refine ⟨⟨surv_lo (Γ * A ^ 4) Q hage, ?_⟩, ?_, ?_⟩
  · have hp : 0 < Γ * A ^ 4 := mul_pos hΓ hA
    calc Real.exp (-(Γ * A ^ 4)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · intro T hT0 hS
    by_contra hT
    have hT' : T < M := not_le.mp hT
    have h1 := half_generic Γ M T hΓ hb2 hT0 hT'
    have h5 := Real.add_one_le_exp (-(Γ * T ^ 4))
    linarith
  · have h4 : Filter.Tendsto (fun T : ℝ => Γ * T ^ 4) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).const_mul_atTop hΓ
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h4

set_option maxRecDepth 10000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hΓ, hb⟩ := gamma_bounds w h
  have hb1 : w.Γ * (10 ^ 41 * 10 ^ 500 * 10 ^ 11) ≤ 1 := by
    rw [← split1]
    exact hb
  have hb2 : w.Γ * (((10 : ℝ) ^ 137) ^ 4 * 10 ^ 4) ≤ 1 := by
    rw [← split2]
    exact hb
  have hQpos : (0 : ℝ) < (10 : ℝ) ^ 500 := by positivity
  have ha : ageYears ^ 4 ≤ (10 : ℝ) ^ 41 := by norm_num [ageYears]
  have hA : (0 : ℝ) < ageYears ^ 4 := by norm_num [ageYears]
  exact core w.Γ ((10 : ℝ) ^ 500) ((10 : ℝ) ^ 137) ageYears hΓ hQpos hb1 hb2 ha hA

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨⟨_, h⟩, _⟩
  simp [survival] at h
