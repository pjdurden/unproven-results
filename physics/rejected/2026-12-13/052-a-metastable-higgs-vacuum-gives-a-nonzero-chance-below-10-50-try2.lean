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
/-- Age of the universe, in years (1.38 × 10^10). -/
def ageOfUniverse : ℝ := 138 * 10 ^ 8

/-- Probability that at least one true-vacuum bubble has nucleated in a past light-cone
four-volume of about `T^4`, given the nucleation rate `Γ` (Poisson survival law). -/
def priorDecayProb (w : World) (T : ℝ) : ℝ := 1 - Real.exp (-(w.Γ * T ^ 4))

/-- The universe's decay so far is possible but had probability below 10^-500
(written as 1/(10^100)^5), and the bubble wall never attains a terminal speed:
at every moment it is later strictly faster. -/
def Result (w : World) : Prop :=
  0 < priorDecayProb w ageOfUniverse ∧
  priorDecayProb w ageOfUniverse < 1 / ((10 : ℝ) ^ 100) ^ 5 ∧
  ∀ t : ℝ, ∃ t' > t, w.wallSpeed t < w.wallSpeed t'

-- @@ Proof
lemma ageU_pos : 0 < ageOfUniverse := by
  unfold ageOfUniverse; norm_num

lemma ageU_pow : ageOfUniverse ^ 4 ≤ (10 : ℝ) ^ 44 := by
  unfold ageOfUniverse; norm_num

lemma key_ineq (x B C D : ℝ) (hC : 0 < C) (hD : 1 < D)
    (h : x * (B * C * D) ≤ C) : x * B < 1 := by
  have h1 : (x * B * D) * C ≤ 1 * C := by
    have e : x * (B * C * D) = x * B * D * C := by ring
    rw [one_mul, ← e]
    exact h
  have h2 : x * B * D ≤ 1 := le_of_mul_le_mul_right h1 hC
  by_contra hn
  have hn' : 1 ≤ x * B := not_lt.mp hn
  have h3 : 1 * D ≤ x * B * D :=
    mul_le_mul_of_nonneg_right hn' (le_of_lt (lt_trans zero_lt_one hD))
  linarith

lemma exposure_abstract (Γ A τ a B C D : ℝ) (hΓ : 0 ≤ Γ) (hA : 0 ≤ A)
    (hΓτ : Γ * τ ^ 4 = 1) (ha0 : 0 ≤ a) (ha : a ≤ τ)
    (hsplit : a ^ 4 = B * C * D) (hAC : A ^ 4 ≤ C) (hB : 0 < B) (hC : 0 < C)
    (hD : 1 < D) :
    Γ * A ^ 4 < 1 / B := by
  have hx0 : 0 ≤ Γ * A ^ 4 := mul_nonneg hΓ (pow_nonneg hA 4)
  have hxτ : Γ * A ^ 4 * τ ^ 4 = A ^ 4 := by
    calc Γ * A ^ 4 * τ ^ 4 = (Γ * τ ^ 4) * A ^ 4 := by ring
      _ = A ^ 4 := by rw [hΓτ, one_mul]
  have h1 : a ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ ha0 ha 4
  have h3 : Γ * A ^ 4 * (B * C * D) ≤ C := by
    rw [← hsplit]
    calc Γ * A ^ 4 * a ^ 4 ≤ Γ * A ^ 4 * τ ^ 4 := mul_le_mul_of_nonneg_left h1 hx0
      _ = A ^ 4 := hxτ
      _ ≤ C := hAC
  have hk : Γ * A ^ 4 * B < 1 := key_ineq (Γ * A ^ 4) B C D hC hD h3
  rw [lt_div_iff₀ hB]
  exact hk

set_option maxRecDepth 100000 in
lemma exposure_base (Γ A τ X : ℝ) (hΓ : 0 ≤ Γ) (hA : 0 ≤ A) (hX : 1 < X)
    (hΓτ : Γ * τ ^ 4 = 1) (ha : X ^ 138 ≤ τ) (hAC : A ^ 4 ≤ X ^ 44) :
    Γ * A ^ 4 < 1 / (X ^ 100) ^ 5 := by
  have hX0 : 0 < X := by linarith
  have hsplit : (X ^ 138) ^ 4 = (X ^ 100) ^ 5 * X ^ 44 * X ^ 8 := by ring
  have ha0 : (0 : ℝ) ≤ X ^ 138 := by positivity
  have hB : (0 : ℝ) < (X ^ 100) ^ 5 := by positivity
  have hC : (0 : ℝ) < X ^ 44 := by positivity
  have h2 : 1 < X ^ 2 := by nlinarith
  have h4 : 1 < X ^ 4 := by
    have e : X ^ 4 = X ^ 2 * X ^ 2 := by ring
    rw [e]; nlinarith
  have h8 : 1 < X ^ 8 := by
    have e : X ^ 8 = X ^ 4 * X ^ 4 := by ring
    rw [e]; nlinarith
  exact exposure_abstract Γ A τ (X ^ 138) ((X ^ 100) ^ 5) (X ^ 44) (X ^ 8) hΓ hA hΓτ
    ha0 ha hsplit hAC hB hC h8

set_option maxRecDepth 100000 in
lemma exposure_small (w : World) (τ : ℝ) (hΓτ : w.Γ * τ ^ 4 = 1)
    (hlo : (10 : ℝ) ^ 138 ≤ τ) :
    w.Γ * ageOfUniverse ^ 4 < 1 / ((10 : ℝ) ^ 100) ^ 5 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  exact exposure_base w.Γ ageOfUniverse τ 10 w.Γ_nonneg ageU_pos.le h10 hΓτ hlo ageU_pow

lemma prob_le (w : World) (T : ℝ) : priorDecayProb w T ≤ w.Γ * T ^ 4 := by
  unfold priorDecayProb
  linarith [Real.add_one_le_exp (-(w.Γ * T ^ 4))]

lemma prob_pos (w : World) (T : ℝ) (hΓ : 0 < w.Γ) (hT : 0 < T) :
    0 < priorDecayProb w T := by
  have hx : 0 < w.Γ * T ^ 4 := mul_pos hΓ (pow_pos hT 4)
  unfold priorDecayProb
  have h := Real.exp_lt_exp.mpr (show -(w.Γ * T ^ 4) < 0 by linarith)
  rw [Real.exp_zero] at h
  linarith

lemma wall_keeps_accelerating (w : World)
    (hwall : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) (t : ℝ) :
    ∃ t' > t, w.wallSpeed t < w.wallSpeed t' := by
  have h1 : ∀ᶠ s in Filter.atTop, w.wallSpeed t < w.wallSpeed s :=
    hwall.eventually (lt_mem_nhds (w.wall_subluminal t))
  obtain ⟨s, hs1, hs2⟩ := (h1.and (Filter.eventually_gt_atTop t)).exists
  exact ⟨s, hs2, hs1⟩

set_option maxRecDepth 100000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hΓ, hwall, τ, _, hΓτ, hlo, _⟩ := h
  have h1 : priorDecayProb w ageOfUniverse ≤ w.Γ * ageOfUniverse ^ 4 :=
    prob_le w ageOfUniverse
  have h2 : w.Γ * ageOfUniverse ^ 4 < 1 / ((10 : ℝ) ^ 100) ^ 5 :=
    exposure_small w τ hΓτ hlo
  have h0 : 0 < priorDecayProb w ageOfUniverse := prob_pos w ageOfUniverse hΓ ageU_pos
  have h3 : ∀ t : ℝ, ∃ t' > t, w.wallSpeed t < w.wallSpeed t' :=
    wall_keeps_accelerating w hwall
  unfold Result
  refine ⟨h0, ?_, h3⟩
  exact lt_of_le_of_lt h1 h2

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  intro hR
  have h := hR.1
  change 0 < 1 - Real.exp (-(0 * ageOfUniverse ^ 4)) at h
  rw [zero_mul, neg_zero, Real.exp_zero, sub_self] at h
  exact lt_irrefl _ h
