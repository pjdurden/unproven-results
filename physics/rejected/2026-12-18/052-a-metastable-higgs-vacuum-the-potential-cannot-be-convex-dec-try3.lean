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
/-- Four-volume (yr · ly³) of a box 10^11 yr by (10^11 ly)³, which contains our whole
past light cone. -/
def boxVolume : ℝ := ((10 : ℝ) ^ 11) ^ 4

/-- A metastable world: the Higgs potential is not convex; the Poisson probability that a
bubble nucleated in the 10^11-year box is below 10^-500; and survival of a four-volume t^4
has probability tending to zero. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  (1 - Real.exp (-(w.Γ * boxVolume))) * (10 : ℝ) ^ 500 < 1 ∧
  Filter.Tendsto (fun t : ℝ => Real.exp (-(w.Γ * t ^ 4))) Filter.atTop (nhds 0)

-- @@ Proof
lemma prob_bound (a N : ℝ) (hN : 0 ≤ N) (h : a * N < 1) :
    (1 - Real.exp (-a)) * N < 1 := by
  have hexp := Real.add_one_le_exp (-a)
  have h2 : (1 - Real.exp (-a)) * N ≤ a * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN
  linarith

lemma key_bound (Γ τ c A K : ℝ) (hΓ : 0 < Γ) (hτ : Γ * τ ^ 4 = 1)
    (hc : 0 ≤ c) (hlo : c ≤ τ) (hAK : A * K < c ^ 4) : Γ * A * K < 1 := by
  have hp : c ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ hc hlo 4
  have h1 : Γ * (A * K) < Γ * c ^ 4 := mul_lt_mul_of_pos_left hAK hΓ
  have h2 : Γ * c ^ 4 ≤ Γ * τ ^ 4 := mul_le_mul_of_nonneg_left hp hΓ.le
  have h3 : Γ * A * K = Γ * (A * K) := mul_assoc Γ A K
  linarith

set_option maxRecDepth 100000 in
lemma num_ineq : ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 < ((10 : ℝ) ^ 138) ^ 4 := by
  norm_num

set_option maxRecDepth 100000 in
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨⟨φ, hφ⟩, hΓ, -, τ, -, hτ, hlo, -⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hconv
    have h := IsMinOn.of_isLocalMin_of_convex_univ w.v_localMin hconv φ
    linarith
  · have hc : (0 : ℝ) ≤ (10 : ℝ) ^ 138 := by positivity
    have hg : w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 < 1 :=
      key_bound w.Γ τ ((10 : ℝ) ^ 138) (((10 : ℝ) ^ 11) ^ 4) ((10 : ℝ) ^ 500)
        hΓ hτ hc hlo num_ineq
    have hN : (0 : ℝ) ≤ (10 : ℝ) ^ 500 := by positivity
    unfold boxVolume
    exact prob_bound (w.Γ * ((10 : ℝ) ^ 11) ^ 4) ((10 : ℝ) ^ 500) hN hg
  · have h1 : Filter.Tendsto (fun t : ℝ => w.Γ * t ^ 4) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hΓ (Filter.tendsto_pow_atTop (by norm_num))
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, _, h⟩
  have h' : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.congr (fun t => by simp) h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
