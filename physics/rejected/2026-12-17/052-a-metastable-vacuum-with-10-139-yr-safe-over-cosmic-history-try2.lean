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
/-- Four-volume of the past light cone of depth `T` in flat spacetime (c = 1): ∫₀ᵀ (4π/3) r³ dr = (π/3) T⁴. -/
def lightConeVol (T : ℝ) : ℝ := Real.pi / 3 * T ^ 4

/-- Poisson survival probability: no bubble nucleated in the past light cone of depth `T`. -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * lightConeVol T))

def Result (w : World) : Prop :=
  (∀ T : ℝ, 0 ≤ T → T ≤ 14 * 10 ^ 9 → 1 - 1 / (10 : ℝ) ^ 500 < survival w T) ∧
  (∀ T : ℝ, (10 : ℝ) ^ 150 ≤ T → survival w T < 1 / (10 : ℝ) ^ 40)

-- @@ Proof
lemma pow4_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 : a * a ≤ b * b := mul_self_le_mul_self ha hab
  have h4 : (a * a) * (a * a) ≤ (b * b) * (b * b) :=
    mul_self_le_mul_self (mul_self_nonneg a) h2
  calc a ^ 4 = (a * a) * (a * a) := by ring
    _ ≤ (b * b) * (b * b) := h4
    _ = b ^ 4 := by ring

lemma mul_le_one_of (Γ x y : ℝ) (hΓ : 0 ≤ Γ) (hxy : x ≤ y) (h : Γ * y = 1) :
    Γ * x ≤ 1 := by
  have := mul_le_mul_of_nonneg_left hxy hΓ
  linarith

lemma one_le_mul_of (Γ x y : ℝ) (hΓ : 0 ≤ Γ) (hxy : y ≤ x) (h : Γ * y = 1) :
    1 ≤ Γ * x := by
  have := mul_le_mul_of_nonneg_left hxy hΓ
  linarith

lemma gamma_le (w : World) (h : Hypothesis w) : w.Γ * (10 : ℝ) ^ 552 ≤ 1 := by
  obtain ⟨_, _, _, τ, _, hΓτ, hlo, _⟩ := h
  have n : (138 * 4 : ℕ) = 552 := by norm_num
  have e : ((10 : ℝ) ^ 138) ^ 4 = (10 : ℝ) ^ 552 := by
    rw [← n, pow_mul]
  have h1 : (10 : ℝ) ^ 552 ≤ τ ^ 4 := by
    rw [← e]
    exact pow4_le (by positivity) hlo
  exact mul_le_one_of w.Γ _ _ w.Γ_nonneg h1 hΓτ

lemma gamma_ge (w : World) (h : Hypothesis w) : 1 ≤ w.Γ * (10 : ℝ) ^ 560 := by
  obtain ⟨_, _, _, τ, hτ, hΓτ, _, hhi⟩ := h
  have n : (140 * 4 : ℕ) = 560 := by norm_num
  have e : ((10 : ℝ) ^ 140) ^ 4 = (10 : ℝ) ^ 560 := by
    rw [← n, pow_mul]
  have h1 : τ ^ 4 ≤ (10 : ℝ) ^ 560 := by
    rw [← e]
    exact pow4_le hτ.le hhi
  exact one_le_mul_of w.Γ _ _ w.Γ_nonneg h1 hΓτ

lemma pi_third_le : Real.pi / 3 ≤ 2 := by
  rw [div_le_iff₀ (by norm_num)]
  linarith [Real.pi_le_four]

lemma one_le_pi_third : 1 ≤ Real.pi / 3 := by
  rw [le_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_three]

lemma past_core (Γ V a b c : ℝ) (hΓ0 : 0 ≤ Γ) (ha : 0 < a) (hb : 0 < b)
    (hc : 100 ≤ c) (hV : V ≤ 2 * a) (h : Γ * (c * (a * b)) ≤ 1) : Γ * V * b < 1 := by
  have h1 : Γ * V * b ≤ Γ * (2 * a) * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hΓ0) hb.le
  have h2 : 0 ≤ Γ * a * b := mul_nonneg (mul_nonneg hΓ0 ha.le) hb.le
  have h3 : Γ * (c * (a * b)) = c * (Γ * a * b) := by ring
  have h4 : Γ * (2 * a) * b = 2 * (Γ * a * b) := by ring
  have h5 : 100 * (Γ * a * b) ≤ c * (Γ * a * b) := mul_le_mul_of_nonneg_right hc h2
  linarith

lemma doom_core (Γ V a c : ℝ) (hΓ0 : 0 ≤ Γ) (hc : 0 < c) (hV : a * c ≤ V)
    (h : 1 ≤ Γ * a) : c ≤ Γ * V :=
  calc c = 1 * c := (one_mul c).symm
    _ ≤ (Γ * a) * c := mul_le_mul_of_nonneg_right h hc.le
    _ = Γ * (a * c) := mul_assoc _ _ _
    _ ≤ Γ * V := mul_le_mul_of_nonneg_left hV hΓ0

lemma cone_le (T K : ℝ) (hK : T ^ 4 ≤ K) : lightConeVol T ≤ 2 * K := by
  unfold lightConeVol
  have h4 : 0 ≤ T ^ 4 := by positivity
  have h5 : Real.pi / 3 * T ^ 4 ≤ 2 * T ^ 4 := mul_le_mul_of_nonneg_right pi_third_le h4
  linarith

lemma cone_ge (T K : ℝ) (hK : K ≤ T ^ 4) : K ≤ lightConeVol T := by
  unfold lightConeVol
  have h4 : 0 ≤ T ^ 4 := by positivity
  have h5 : 1 * T ^ 4 ≤ Real.pi / 3 * T ^ 4 :=
    mul_le_mul_of_nonneg_right one_le_pi_third h4
  linarith

lemma past_abs (Γ V A B C : ℝ) (hΓ0 : 0 ≤ Γ) (hA : 0 < A) (hB : 0 < B) (hC : 100 ≤ C)
    (hV : V ≤ 2 * A) (hΓ : Γ * (C * (A * B)) ≤ 1) :
    1 - 1 / B < Real.exp (-(Γ * V)) := by
  have h1 : Γ * V * B < 1 := past_core Γ V A B C hΓ0 hA hB hC hV hΓ
  have h2 : Γ * V < 1 / B := by
    rw [lt_div_iff₀ hB]
    exact h1
  have he := Real.add_one_le_exp (-(Γ * V))
  linarith

lemma doom_abs (Γ V A D : ℝ) (hΓ0 : 0 ≤ Γ) (hD : 0 < D) (hV : A * D ≤ V)
    (hΓ : 1 ≤ Γ * A) : Real.exp (-(Γ * V)) < 1 / D := by
  have hy : D ≤ Γ * V := doom_core Γ V A D hΓ0 hD hV hΓ
  have he := Real.add_one_le_exp (Γ * V)
  have hlt : D < Real.exp (Γ * V) := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) hD).mpr hlt

set_option maxRecDepth 10000 in
lemma past_safe (w : World) (h : Hypothesis w) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T ≤ 14 * 10 ^ 9) : 1 - 1 / (10 : ℝ) ^ 500 < survival w T := by
  have hΓ : w.Γ * ((10 : ℝ) ^ 11 * ((10 : ℝ) ^ 41 * (10 : ℝ) ^ 500)) ≤ 1 := by
    have n : (11 + (41 + 500) : ℕ) = 552 := by norm_num
    have e : (10 : ℝ) ^ 11 * ((10 : ℝ) ^ 41 * (10 : ℝ) ^ 500) = (10 : ℝ) ^ 552 := by
      rw [← n, pow_add, pow_add]
    rw [e]
    exact gamma_le w h
  have hK : T ^ 4 ≤ (10 : ℝ) ^ 41 := by
    have h1 : T ^ 4 ≤ ((14 : ℝ) * 10 ^ 9) ^ 4 := pow4_le hT0 hT
    have h2 : ((14 : ℝ) * 10 ^ 9) ^ 4 ≤ (10 : ℝ) ^ 41 := by norm_num
    exact le_trans h1 h2
  have hV : lightConeVol T ≤ 2 * (10 : ℝ) ^ 41 := cone_le T _ hK
  unfold survival
  exact past_abs w.Γ (lightConeVol T) ((10 : ℝ) ^ 41) ((10 : ℝ) ^ 500) ((10 : ℝ) ^ 11)
    w.Γ_nonneg (by positivity) (by positivity) (by norm_num) hV hΓ

set_option maxRecDepth 10000 in
lemma future_doom (w : World) (h : Hypothesis w) (T : ℝ) (hT : (10 : ℝ) ^ 150 ≤ T) :
    survival w T < 1 / (10 : ℝ) ^ 40 := by
  have hΓ : 1 ≤ w.Γ * (10 : ℝ) ^ 560 := gamma_ge w h
  have hT4 : (10 : ℝ) ^ 560 * (10 : ℝ) ^ 40 ≤ T ^ 4 := by
    have n1 : (560 + 40 : ℕ) = 600 := by norm_num
    have n2 : (150 * 4 : ℕ) = 600 := by norm_num
    have e : (10 : ℝ) ^ 560 * (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 150) ^ 4 := by
      rw [← pow_add, ← pow_mul, n1, n2]
    rw [e]
    exact pow4_le (by positivity) hT
  have hV : (10 : ℝ) ^ 560 * (10 : ℝ) ^ 40 ≤ lightConeVol T := cone_ge T _ hT4
  unfold survival
  exact doom_abs w.Γ (lightConeVol T) ((10 : ℝ) ^ 560) ((10 : ℝ) ^ 40)
    w.Γ_nonneg (by positivity) hV hΓ

set_option maxRecDepth 10000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact ⟨fun T h0 h1 => past_safe w h T h0 h1, fun T hT => future_doom w h T hT⟩

set_option maxRecDepth 10000 in
theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, h⟩
  have h1 := h ((10 : ℝ) ^ 150) le_rfl
  simp only [survival, zero_mul, neg_zero, Real.exp_zero] at h1
  have h2 : (1 : ℝ) / (10 : ℝ) ^ 40 < 1 := by norm_num
  linarith
