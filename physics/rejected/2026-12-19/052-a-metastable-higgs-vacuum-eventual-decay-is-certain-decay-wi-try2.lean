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
/-- Poisson survival probability of a spacetime region of four-volume `X` (yr⁴). -/
def survival (w : World) (X : ℝ) : ℝ := Real.exp (-(w.Γ * X))

/-- Warning-time fraction after `n` years: one minus the running average of the
(yearly sampled) wall speed. -/
def lagFraction (w : World) (n : ℕ) : ℝ :=
  1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w.wallSpeed (i : ℝ)

/-- Decay is eventually certain, yet a region larger than our past light cone survives
with probability at least `1 - 10^-500`, and the warning before the wall arrives becomes
a vanishing fraction of the elapsed time. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  (1 : ℝ) - 1 / (10 : ℝ) ^ 500 ≤ survival w (((10 : ℝ) ^ 11) ^ 4) ∧
  Filter.Tendsto (lagFraction w) Filter.atTop (nhds 0)

-- @@ Proof
open Filter

lemma pow_id (x a : ℝ) : a * (x ^ 11) ^ 4 * x ^ 500 * x ^ 8 = a * (x ^ 138) ^ 4 := by
  ring

lemma lin_aux (a b e : ℝ) (h1 : a ≤ b) (h2 : -a + 1 ≤ e) : 1 - b ≤ e := by
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hΓ, hwall, τ, -, hΓτ, hlo, -⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Tendsto (fun X : ℝ => w.Γ * X) atTop atTop :=
      Tendsto.const_mul_atTop hΓ tendsto_id
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    exact h2
  · have hτ4 : ((10 : ℝ) ^ 138) ^ 4 ≤ τ ^ 4 := by gcongr
    have hΓle : w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ 1 := by
      calc w.Γ * ((10 : ℝ) ^ 138) ^ 4 ≤ w.Γ * τ ^ 4 :=
            mul_le_mul_of_nonneg_left hτ4 w.Γ_nonneg
        _ = 1 := hΓτ
    have hnn : 0 ≤ w.Γ * ((10 : ℝ) ^ 11) ^ 4 := mul_nonneg w.Γ_nonneg (by positivity)
    have key : w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 ≤ 1 := by
      calc w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500
          ≤ w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 * (10 : ℝ) ^ 8 :=
            le_mul_of_one_le_right (mul_nonneg hnn (by positivity)) (by norm_num)
        _ = w.Γ * ((10 : ℝ) ^ 138) ^ 4 := pow_id 10 w.Γ
        _ ≤ 1 := hΓle
    have ha : w.Γ * ((10 : ℝ) ^ 11) ^ 4 ≤ 1 / (10 : ℝ) ^ 500 := by
      rw [le_div_iff₀ (by positivity)]
      exact key
    have he := Real.add_one_le_exp (-(w.Γ * ((10 : ℝ) ^ 11) ^ 4))
    show (1 : ℝ) - 1 / (10 : ℝ) ^ 500 ≤ Real.exp (-(w.Γ * ((10 : ℝ) ^ 11) ^ 4))
    exact lin_aux _ _ _ ha he
  · have hn : Tendsto (fun n : ℕ => w.wallSpeed (n : ℝ)) atTop (nhds 1) :=
      hwall.comp tendsto_natCast_atTop_atTop
    have hc := hn.cesaro
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    have h4 : (1 : ℝ) - 1 = 0 := sub_self 1
    rw [h4] at h3
    exact h3

def deadWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨deadWorld, ?_⟩
  rintro ⟨h1, -, -⟩
  have hs : survival deadWorld = fun _ => (1 : ℝ) := by
    funext X
    show Real.exp (-((0 : ℝ) * X)) = 1
    simp
  rw [hs] at h1
  exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
