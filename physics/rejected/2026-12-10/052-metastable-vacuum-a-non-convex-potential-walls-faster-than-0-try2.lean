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
/-- Metastability consequences: non-convex potential, wall eventually faster than 0.99 c,
expected bubble count in a four-volume `T^4` at most `(T/10^138)^4`, and at least one
expected bubble once `T ≥ 10^140` years. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  Filter.Eventually (fun t => (99 / 100 : ℝ) < w.wallSpeed t) Filter.atTop ∧
  (∀ T : ℝ, 0 ≤ T → w.Γ * T ^ 4 ≤ (T / (10 : ℝ) ^ 138) ^ 4) ∧
  (∀ T : ℝ, (10 : ℝ) ^ 140 ≤ T → 1 ≤ w.Γ * T ^ 4)

-- @@ Proof
lemma pow4_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h1 : 0 ≤ b - a := sub_nonneg.2 hab
  have h2 : a ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg ha h1, mul_nonneg h1 h1]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

lemma rare_bound {Γ τ T : ℝ} {n : ℕ} (hBτ : (10 : ℝ) ^ n ≤ τ) (hΓτ : Γ * τ ^ 4 = 1)
    (hΓ : 0 ≤ Γ) : Γ * T ^ 4 ≤ (T / (10 : ℝ) ^ n) ^ 4 := by
  have hB : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have h4 : ((10 : ℝ) ^ n) ^ 4 ≤ τ ^ 4 := pow4_le hB.le hBτ
  have hB4 : (0 : ℝ) < ((10 : ℝ) ^ n) ^ 4 := by positivity
  have hT4 : 0 ≤ Γ * T ^ 4 := mul_nonneg hΓ (by positivity)
  rw [div_pow, le_div_iff₀ hB4]
  calc Γ * T ^ 4 * ((10 : ℝ) ^ n) ^ 4 ≤ Γ * T ^ 4 * τ ^ 4 :=
        mul_le_mul_of_nonneg_left h4 hT4
    _ = T ^ 4 * (Γ * τ ^ 4) := by ring
    _ = T ^ 4 := by rw [hΓτ, mul_one]

lemma certain_bound {Γ τ C T : ℝ} (hτ : 0 < τ) (hτC : τ ≤ C) (hCT : C ≤ T)
    (hΓτ : Γ * τ ^ 4 = 1) (hΓ : 0 ≤ Γ) : 1 ≤ Γ * T ^ 4 := by
  have h4 : τ ^ 4 ≤ T ^ 4 := pow4_le hτ.le (le_trans hτC hCT)
  calc (1 : ℝ) = Γ * τ ^ 4 := hΓτ.symm
    _ ≤ Γ * T ^ 4 := mul_le_mul_of_nonneg_left h4 hΓ

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨⟨φ, hφ⟩, _hΓ, hwall, τ, hτpos, hΓτ, hlo, hhi⟩ := h
  unfold Result
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hconv
    have hmin : w.V w.v ≤ w.V φ :=
      IsMinOn.of_isLocalMin_of_convex_univ w.v_localMin hconv φ
    linarith
  · have h99 : (99 / 100 : ℝ) < 1 := by norm_num
    have hev := hwall.eventually (Ioi_mem_nhds h99)
    filter_upwards [hev] with t ht
    exact ht
  · intro T _
    exact rare_bound hlo hΓτ w.Γ_nonneg
  · intro T hT
    exact certain_bound hτpos hhi hT hΓτ w.Γ_nonneg

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => zero_lt_one⟩, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨_, hw, _⟩ := h
  obtain ⟨t, ht⟩ := hw.exists
  have h0 : (99 / 100 : ℝ) < 0 := ht
  norm_num at h0
