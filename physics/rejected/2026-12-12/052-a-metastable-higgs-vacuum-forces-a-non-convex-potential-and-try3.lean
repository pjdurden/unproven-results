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
/-- The SM effective potential is not convex, and the bubble wall never attains a
terminal speed: at every moment it will later be strictly faster. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ t : ℝ, ∃ s : ℝ, t < s ∧ w.wallSpeed t < w.wallSpeed s

-- @@ Proof
lemma notConvex (w : World) (φ : ℝ) (hφ : w.V φ < w.V w.v) :
    ¬ ConvexOn ℝ Set.univ w.V := by
  intro hcv
  have hloc : ∀ᶠ x in nhds w.v, w.V w.v ≤ w.V x := w.v_localMin
  have hc : Continuous (fun t : ℝ => (1 - t) * w.v + t * φ) := by fun_prop
  have hg : Filter.Tendsto (fun t : ℝ => (1 - t) * w.v + t * φ) (nhds 0) (nhds w.v) := by
    have := hc.tendsto 0
    simpa using this
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      w.V w.v ≤ w.V ((1 - t) * w.v + t * φ) :=
    (hg.mono_left nhdsWithin_le_nhds).eventually hloc
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have e3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  have hconv := hcv.2 (Set.mem_univ w.v) (Set.mem_univ φ)
    (by linarith : (0 : ℝ) ≤ 1 - t) h2.le (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconv
  nlinarith [mul_lt_mul_of_pos_left hφ h2, h1, hconv]

lemma wall_accel (w : World)
    (hlim : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    ∀ t : ℝ, ∃ s : ℝ, t < s ∧ w.wallSpeed t < w.wallSpeed s := by
  intro t
  have e1 : ∀ᶠ s in Filter.atTop, w.wallSpeed t < w.wallSpeed s :=
    hlim.eventually (lt_mem_nhds (w.wall_subluminal t))
  have e2 : ∀ᶠ s in Filter.atTop, t < s := Filter.eventually_gt_atTop t
  obtain ⟨s, hs1, hs2⟩ := (e2.and e1).exists
  exact ⟨s, hs1, hs2⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨⟨φ, hφ⟩, _, hlim, _⟩ := h
  exact ⟨notConvex w φ hφ, wall_accel w hlim⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨s, _, hs⟩ := h 0
  exact lt_irrefl _ hs
