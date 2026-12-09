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
/-- The SM effective potential is not convex, and the true-vacuum bubble wall never
reaches a terminal speed: at every moment there is a later moment where it moves faster. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ T : ℝ, ∃ t : ℝ, T < t ∧ w.wallSpeed T < w.wallSpeed t

-- @@ Proof
lemma not_convex_of_localMin_lower (V : ℝ → ℝ) (v φ : ℝ) (hmin : IsLocalMin V v)
    (hlow : V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |φ - v| + 1 := ⟨_, rfl⟩
  have habs : 0 ≤ |φ - v| := abs_nonneg _
  have hdpos : 0 < d := by rw [hd]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 2 : ℝ) (ε / (2 * d)) := ⟨_, rfl⟩
  have h2d : 0 < 2 * d := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (by norm_num) (div_pos hε h2d)
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact min_le_left _ _
  have ht2 : t ≤ ε / (2 * d) := by rw [ht]; exact min_le_right _ _
  have ht3 : t * (2 * d) ≤ ε := (le_div_iff₀ h2d).mp ht2
  have hdist : dist ((1 - t) * v + t * φ) v < ε := by
    rw [Real.dist_eq]
    have e : (1 - t) * v + t * φ - v = t * (φ - v) := by ring
    rw [e, abs_mul, abs_of_pos ht0]
    have h1 : t * |φ - v| ≤ t * d := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      rw [hd]; linarith
    linarith
  have hge : V v ≤ V ((1 - t) * v + t * φ) := hball hdist
  have hconv := hc.2 (Set.mem_univ v) (Set.mem_univ φ)
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hm : t * V φ < t * V v := mul_lt_mul_of_pos_left hlow ht0
  nlinarith

lemma wall_keeps_accelerating (w : World)
    (h : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) (T : ℝ) :
    ∃ t : ℝ, T < t ∧ w.wallSpeed T < w.wallSpeed t := by
  have hev : ∀ᶠ t in Filter.atTop, w.wallSpeed T < w.wallSpeed t :=
    h.eventually (lt_mem_nhds (w.wall_subluminal T))
  have hev2 : ∀ᶠ t in Filter.atTop, T < t := Filter.eventually_gt_atTop T
  obtain ⟨t, h1, h2⟩ := (hev2.and hev).exists
  exact ⟨t, h1, h2⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨⟨φ, hφ⟩, _, hwall, _⟩
  exact ⟨not_convex_of_localMin_lower w.V w.v φ w.v_localMin hφ,
    fun T => wall_keeps_accelerating w hwall T⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => by norm_num⟩, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨t, _, ht⟩ := h 0
  exact lt_irrefl (0 : ℝ) ht
