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
four-volume of order `T⁴` (T in years). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Age of the universe, rounded up: 1.4·10¹⁰ years. -/
def ageBound : ℝ := 14 * 10 ^ 9

/-- The probability 10⁻⁵⁰⁰. -/
def tinyProb : ℝ := 1 / 10 ^ 500

/-- (1) a continuous potential has a tunnelling exit point `ψ ≠ v` at the false-vacuum
energy; (2) survival probability tends to zero; (3) over the age of the universe
survival probability exceeds `1 - 10⁻⁵⁰⁰`. -/
def Result (w : World) : Prop :=
  (Continuous w.V → ∃ ψ : ℝ, ψ ≠ w.v ∧ w.V ψ = w.V w.v) ∧
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  ∀ T : ℝ, 0 ≤ T → T ≤ ageBound → 1 - tinyProb < survival w T

-- @@ Proof
lemma ten_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ 10 ^ n := by positivity

lemma gamma_generic (g τ B : ℝ) (hg : 0 ≤ g) (hB : 0 ≤ B) (hτ : B ≤ τ)
    (h : g * τ ^ 4 = 1) : g * B ^ 4 ≤ 1 := by
  have h4 : B ^ 4 ≤ τ ^ 4 := by gcongr
  have := mul_le_mul_of_nonneg_left h4 hg
  linarith

lemma gamma_small (w : World) (h : Hypothesis w) : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
  obtain ⟨_, _, _, τ, _, hΓτ, hlo, _⟩ := h
  exact gamma_generic w.Γ τ ((10 : ℝ) ^ 138) w.Γ_nonneg (ten_pow_nonneg 138) hlo hΓτ

lemma early_generic (g T A P Q : ℝ) (hg : 0 ≤ g) (hT0 : 0 ≤ T) (hTA : T ≤ A)
    (hP : 0 < P) (hQ : 1 < Q) (hk : g * (A ^ 4 * P * Q) ≤ 1) :
    1 - 1 / P < Real.exp (-(g * T ^ 4)) := by
  have hT4 : T ^ 4 ≤ A ^ 4 := by gcongr
  have h1 : g * T ^ 4 * P ≤ g * A ^ 4 * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT4 hg) hP.le
  have hnn : 0 ≤ g * A ^ 4 * P :=
    mul_nonneg (mul_nonneg hg (le_trans (pow_nonneg hT0 4) hT4)) hP.le
  have h2 : g * A ^ 4 * P < 1 := by
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hQ.le)]
  have h3 : g * T ^ 4 < 1 / P := by
    rw [lt_div_iff₀ hP]
    linarith
  have he := Real.add_one_le_exp (-(g * T ^ 4))
  linarith

lemma ageBound_le : ageBound ≤ (10 : ℝ) ^ 11 := by
  unfold ageBound
  norm_num

lemma tinyProb_eq : tinyProb = 1 / (10 : ℝ) ^ 500 := rfl

lemma survival_eq (w : World) (T : ℝ) : survival w T = Real.exp (-(w.Γ * T ^ 4)) := rfl

lemma survival_early (w : World) (h : Hypothesis w) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T ≤ ageBound) : 1 - tinyProb < survival w T := by
  have hg : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := gamma_small w h
  have hT' : T ≤ (10 : ℝ) ^ 11 := le_trans hT ageBound_le
  have he : (138 : ℕ) * 4 = 11 * 4 + 500 + 8 := by norm_num
  have hid : ((10 : ℝ) ^ 138) ^ 4 =
      ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 * (10 : ℝ) ^ 8 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, he]
  rw [hid] at hg
  have hP : (0 : ℝ) < (10 : ℝ) ^ 500 := by positivity
  have hQ : (1 : ℝ) < (10 : ℝ) ^ 8 := one_lt_pow₀ (by norm_num) (by norm_num)
  have key : 1 - 1 / (10 : ℝ) ^ 500 < Real.exp (-(w.Γ * T ^ 4)) :=
    early_generic w.Γ T ((10 : ℝ) ^ 11) ((10 : ℝ) ^ 500) ((10 : ℝ) ^ 8)
      w.Γ_nonneg hT0 hT' hP hQ hg
  rw [tinyProb_eq, survival_eq]
  exact key

lemma survival_doom (w : World) (hΓ : 0 < w.Γ) :
    Filter.Tendsto (survival w) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun T : ℝ => w.Γ * T ^ 4) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hΓ (Filter.tendsto_pow_atTop (by norm_num))
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

lemma exit_point (w : World) (hφ : ∃ φ : ℝ, w.V φ < w.V w.v) (hc : Continuous w.V) :
    ∃ ψ : ℝ, ψ ≠ w.v ∧ w.V ψ = w.V w.v := by
  obtain ⟨φ, hφ⟩ := hφ
  have hm : ∀ᶠ x in nhds w.v, w.V w.v ≤ w.V x := w.v_localMin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hm
  have hne : φ ≠ w.v := fun e => by rw [e] at hφ; exact lt_irrefl _ hφ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ (w.v - φ) / 2 :=
      ⟨min (ε / 2) ((w.v - φ) / 2), lt_min (by linarith) (by linarith),
        by have := min_le_left (ε / 2) ((w.v - φ) / 2); linarith, min_le_right _ _⟩
    have hu : w.V w.v ≤ w.V (w.v - δ) :=
      hball (show dist (w.v - δ) w.v < ε by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hab : φ ≤ w.v - δ := by linarith
    obtain ⟨ψ, ⟨_, hψ2⟩, hψ⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hφ.le, hu⟩
    exact ⟨ψ, fun e => by linarith, hψ⟩
  · obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ (φ - w.v) / 2 :=
      ⟨min (ε / 2) ((φ - w.v) / 2), lt_min (by linarith) (by linarith),
        by have := min_le_left (ε / 2) ((φ - w.v) / 2); linarith, min_le_right _ _⟩
    have hu : w.V w.v ≤ w.V (w.v + δ) :=
      hball (show dist (w.v + δ) w.v < ε by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hab : w.v + δ ≤ φ := by linarith
    obtain ⟨ψ, ⟨hψ1, _⟩, hψ⟩ := intermediate_value_Icc' hab hc.continuousOn ⟨hφ.le, hu⟩
    exact ⟨ψ, fun e => by linarith, hψ⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact ⟨fun hc => exit_point w h.1 hc, survival_doom w h.2.1,
    fun T hT0 hT => survival_early w h T hT0 hT⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, hd, _⟩
  have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
    refine Filter.Tendsto.congr (fun T => ?_) hd
    show Real.exp (-((0 : ℝ) * T ^ 4)) = 1
    simp
  have h2 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  exact one_ne_zero h2
