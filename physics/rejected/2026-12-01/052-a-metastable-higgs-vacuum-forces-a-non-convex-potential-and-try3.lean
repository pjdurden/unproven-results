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
/-- The claim: the potential is not convex, and the bubble wall has no terminal speed:
its speed at any moment is strictly exceeded at some later moment. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ t₀ : ℝ, ∃ t : ℝ, t₀ < t ∧ w.wallSpeed t₀ < w.wallSpeed t

-- @@ Proof
theorem not_convex_of_lower {V : ℝ → ℝ} {v φ : ℝ} (hloc : IsLocalMin V v)
    (hφ : V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hc
  have hg : Filter.Tendsto (fun s : ℝ => (1 - s) * v + s * φ) (nhds 0) (nhds v) := by
    have hcont : Continuous (fun s : ℝ => (1 - s) * v + s * φ) := by fun_prop
    convert hcont.tendsto 0 using 2
    simp
  have hev := hg.eventually (p := fun x => V v ≤ V x) hloc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  have hs0 : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hs1 : min (δ / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hsδ : min (δ / 2) (1 / 2 : ℝ) ≤ δ / 2 := min_le_left _ _
  set s : ℝ := min (δ / 2) (1 / 2 : ℝ) with hs
  have h1 : V v ≤ V ((1 - s) * v + s * φ) := by
    have hd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      linarith
    exact hδ' hd
  have h2 := hc.2 (Set.mem_univ v) (Set.mem_univ φ) (by linarith : (0 : ℝ) ≤ 1 - s)
    hs0.le (by ring)
  simp only [smul_eq_mul] at h2
  nlinarith [mul_pos hs0 (sub_pos.mpr hφ)]

theorem no_terminal_speed {f : ℝ → ℝ} (hlt : ∀ t, f t < 1)
    (hf : Filter.Tendsto f Filter.atTop (nhds 1)) :
    ∀ t₀ : ℝ, ∃ t : ℝ, t₀ < t ∧ f t₀ < f t := by
  intro t₀
  have h1 : ∀ᶠ t in Filter.atTop, f t₀ < f t :=
    hf.eventually (lt_mem_nhds (hlt t₀))
  have h2 : ∀ᶠ t in Filter.atTop, t₀ < t := Filter.eventually_gt_atTop t₀
  obtain ⟨t, ht2, ht1⟩ := (h2.and h1).exists
  exact ⟨t, ht2, ht1⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨⟨φ, hφ⟩, _, hwall, _⟩ := hw
  exact ⟨not_convex_of_lower w.v_localMin hφ,
    no_terminal_speed w.wall_subluminal hwall⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => by norm_num⟩, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨t, _, ht⟩ := h 0
  exact lt_irrefl _ ht
