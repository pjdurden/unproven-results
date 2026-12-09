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
/-- Current cosmic age, rounded up: 1.4 × 10^10 years. -/
def ageNow : ℝ := 14 * 10 ^ 9

/-- Poisson probability that no true-vacuum bubble has nucleated in the past light-cone
four-volume (~ T⁴) of an observer at time `T` (years). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Survival to the present is overwhelmingly likely (failure probability below 10^-510),
while survival to 10^141 years has probability at most e^(-10000). -/
def Result (w : World) : Prop :=
  1 - 1 / (10 : ℝ) ^ 510 < survival w ageNow ∧
  survival w ((10 : ℝ) ^ 141) ≤ Real.exp (-((10 : ℝ) ^ 4))

-- @@ Proof
lemma rate_upper (w : World) (τ : ℝ) (hτ : w.Γ * τ ^ 4 = 1)
    (hlo : (10 : ℝ) ^ 138 ≤ τ) : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
  calc w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ w.Γ * τ ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 4) w.Γ_nonneg
    _ = 1 := hτ

lemma rate_lower (w : World) (τ : ℝ) (hτ0 : 0 < τ) (hτ : w.Γ * τ ^ 4 = 1)
    (hhi : τ ≤ (10 : ℝ) ^ 140) : 1 ≤ w.Γ * ((10 : ℝ) ^ 140) ^ 4 := by
  calc (1 : ℝ) = w.Γ * τ ^ 4 := hτ.symm
    _ ≤ w.Γ * ((10 : ℝ) ^ 140) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0.le hhi 4) w.Γ_nonneg

lemma now_small (G A N E : ℝ) (hG0 : 0 < G) (hG : G * A ≤ 1) (hkey : N * E < A)
    (hE : 0 < E) : G * N < 1 / E := by
  rw [lt_div_iff₀ hE]
  calc G * N * E = G * (N * E) := mul_assoc G N E
    _ < G * A := mul_lt_mul_of_pos_left hkey hG0
    _ ≤ 1 := hG

lemma key_abs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : (38416 : ℝ) < c) :
    (14 * a) ^ 4 * b < a ^ 4 * b * c := by
  have e1 : (14 * a) ^ 4 * b = 38416 * (a ^ 4 * b) := by ring
  have e2 : a ^ 4 * b * c = c * (a ^ 4 * b) := by ring
  have hp : 0 < a ^ 4 * b := by positivity
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hc hp

set_option maxRecDepth 100000 in
lemma split_pow (x : ℝ) : (x ^ 138) ^ 4 = (x ^ 9) ^ 4 * x ^ 510 * x ^ 6 := by
  calc (x ^ 138) ^ 4 = x ^ (138 * 4) := (pow_mul x 138 4).symm
    _ = x ^ (9 * 4 + 510 + 6) := rfl
    _ = x ^ (9 * 4 + 510) * x ^ 6 := pow_add x (9 * 4 + 510) 6
    _ = x ^ (9 * 4) * x ^ 510 * x ^ 6 := by rw [pow_add x (9 * 4) 510]
    _ = (x ^ 9) ^ 4 * x ^ 510 * x ^ 6 := by rw [pow_mul x 9 4]

set_option maxRecDepth 100000 in
lemma key_num :
    (14 * (10 : ℝ) ^ 9) ^ 4 * (10 : ℝ) ^ 510 < ((10 : ℝ) ^ 138) ^ 4 := by
  rw [split_pow 10]
  exact key_abs _ _ _ (by positivity) (by positivity) (by norm_num)

set_option maxRecDepth 100000 in
lemma scale_gen (x : ℝ) : (x ^ 140) ^ 4 * x ^ 4 = (x ^ 141) ^ 4 := by
  calc (x ^ 140) ^ 4 * x ^ 4 = (x ^ 140 * x) ^ 4 := (mul_pow _ _ _).symm
    _ = (x ^ (140 + 1)) ^ 4 := by rw [pow_succ x 140]
    _ = (x ^ 141) ^ 4 := rfl

lemma scale_num :
    ((10 : ℝ) ^ 140) ^ 4 * (10 : ℝ) ^ 4 = ((10 : ℝ) ^ 141) ^ 4 :=
  scale_gen 10

lemma surv_lb (x ε : ℝ) (hx : x < ε) : 1 - ε < Real.exp (-x) := by
  have := Real.add_one_le_exp (-x)
  linarith

set_option maxRecDepth 100000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨_, hΓ, _, τ, hτ0, hτ, hlo, hhi⟩ := hw
  have h1 := rate_upper w τ hτ hlo
  have h2 := rate_lower w τ hτ0 hτ hhi
  refine ⟨?_, ?_⟩
  · have hE : (0 : ℝ) < (10 : ℝ) ^ 510 := by positivity
    have hx : w.Γ * (14 * (10 : ℝ) ^ 9) ^ 4 < 1 / (10 : ℝ) ^ 510 :=
      now_small w.Γ (((10 : ℝ) ^ 138) ^ 4) ((14 * (10 : ℝ) ^ 9) ^ 4)
        ((10 : ℝ) ^ 510) hΓ h1 key_num hE
    have hs := surv_lb _ _ hx
    unfold survival ageNow
    exact hs
  · have hy : (10 : ℝ) ^ 4 ≤ w.Γ * ((10 : ℝ) ^ 141) ^ 4 := by
      calc (10 : ℝ) ^ 4 = 1 * (10 : ℝ) ^ 4 := (one_mul _).symm
        _ ≤ w.Γ * ((10 : ℝ) ^ 140) ^ 4 * (10 : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = w.Γ * (((10 : ℝ) ^ 140) ^ 4 * (10 : ℝ) ^ 4) := mul_assoc _ _ _
        _ = w.Γ * ((10 : ℝ) ^ 141) ^ 4 := by rw [scale_num]
    unfold survival
    exact Real.exp_le_exp.mpr (neg_le_neg hy)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, h⟩
  unfold survival at h
  have h' : -((0 : ℝ) * ((10 : ℝ) ^ 141) ^ 4) ≤ -((10 : ℝ) ^ 4) := Real.exp_le_exp.mp h
  rw [zero_mul, neg_zero] at h'
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 4 := by positivity
  linarith
