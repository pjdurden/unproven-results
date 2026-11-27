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
/-- Lorentz factor of the true-vacuum bubble wall at time `t` after nucleation. -/
def lorentz (w : World) (t : ℝ) : ℝ := (Real.sqrt (1 - w.wallSpeed t ^ 2))⁻¹

def Result (w : World) : Prop :=
  Filter.Tendsto (lorentz w) Filter.atTop Filter.atTop ∧
  ∀ t : ℝ, ∃ t' : ℝ, t < t' ∧ w.wallSpeed t < w.wallSpeed t'

-- @@ Proof
lemma gap_pos (w : World) (t : ℝ) : 0 < Real.sqrt (1 - w.wallSpeed t ^ 2) := by
  apply Real.sqrt_pos.mpr
  have h0 := w.wall_nonneg t
  have h1 := w.wall_subluminal t
  nlinarith

lemma lorentz_tendsto (w : World)
    (hv : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    Filter.Tendsto (lorentz w) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun t => Real.sqrt (1 - w.wallSpeed t ^ 2))
      Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun t => Real.sqrt (1 - w.wallSpeed t ^ 2))
        Filter.atTop (nhds (Real.sqrt (1 - 1 ^ 2))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hv.pow 2)).sqrt
    simpa using this
  rw [Filter.tendsto_atTop]
  intro b
  have hc : (0 : ℝ) < |b| + 1 := by positivity
  have hb : (0 : ℝ) < 1 / (|b| + 1) := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp h1) _ hb] with t ht
  have hs := gap_pos w t
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at ht
  have h2 : Real.sqrt (1 - w.wallSpeed t ^ 2) * (|b| + 1) < 1 := (lt_div_iff₀ hc).mp ht
  have h3 : b * Real.sqrt (1 - w.wallSpeed t ^ 2) ≤
      |b| * Real.sqrt (1 - w.wallSpeed t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self b) hs.le
  show b ≤ (Real.sqrt (1 - w.wallSpeed t ^ 2))⁻¹
  rw [inv_eq_one_div, le_div_iff₀ hs]
  nlinarith

lemma no_terminal (w : World)
    (hv : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    ∀ t : ℝ, ∃ t' : ℝ, t < t' ∧ w.wallSpeed t < w.wallSpeed t' := by
  intro t
  have hlt := w.wall_subluminal t
  have ev := hv.eventually (lt_mem_nhds hlt)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ev
  exact ⟨max T (t + 1), by linarith [le_max_right T (t + 1)], hT _ (le_max_left _ _)⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, hv, _⟩ := h
  exact ⟨lorentz_tendsto w hv, no_terminal w hv⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => one_pos⟩, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨t', _, ht'⟩ := h 0
  exact (lt_irrefl (0 : ℝ)) ht'
