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
def lorentz (w : World) (t : ℝ) : ℝ := 1 / Real.sqrt (1 - w.wallSpeed t ^ 2)

/-- The Higgs potential is not convex, and the bubble wall's Lorentz factor
(finite at every time, since the wall is subluminal) grows without bound. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  Filter.Tendsto (lorentz w) Filter.atTop Filter.atTop

-- @@ Proof
lemma not_convex_of_false_vacuum (V : ℝ → ℝ) (v φ : ℝ) (hloc : IsLocalMin V v)
    (hlow : V φ < V v) : ¬ ConvexOn ℝ Set.univ V := by
  intro hc
  have hloc' : ∀ᶠ y in nhds v, V v ≤ V y := hloc
  have hcont : Continuous (fun t : ℝ => (1 - t) * v + t * φ) := by fun_prop
  have h0 : Filter.Tendsto (fun t : ℝ => (1 - t) * v + t * φ) (nhds 0)
      (nhds (((1 : ℝ) - 0) * v + 0 * φ)) := hcont.tendsto 0
  rw [show ((1 : ℝ) - 0) * v + 0 * φ = v by ring] at h0
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), V v ≤ V ((1 - t) * v + t * φ) :=
    (h0.mono_left nhdsWithin_le_nhds).eventually hloc'
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t, h1t, h2t, h3t⟩ := (h1.and (h2.and h3)).exists
  have hconv := hc.2 (Set.mem_univ v) (Set.mem_univ φ) (by linarith : (0 : ℝ) ≤ 1 - t)
    h2t.le (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconv
  have := mul_lt_mul_of_pos_left hlow h2t
  nlinarith

lemma lorentz_tendsto (s : ℝ → ℝ) (h0 : ∀ t, 0 ≤ s t) (h1 : ∀ t, s t < 1)
    (hT : Filter.Tendsto s Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun t => 1 / Real.sqrt (1 - s t ^ 2)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have hc1 : (1 : ℝ) ≤ max b 1 := le_max_right _ _
  have hbc : b ≤ max b 1 := le_max_left _ _
  have hlim : Filter.Tendsto (fun t => 2 * (max b 1) ^ 2 * (1 - s t)) Filter.atTop
      (nhds (2 * (max b 1) ^ 2 * (1 - 1))) :=
    (tendsto_const_nhds.sub hT).const_mul (2 * (max b 1) ^ 2)
  rw [show 2 * (max b 1) ^ 2 * ((1 : ℝ) - 1) = 0 by ring] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with t ht
  have ht' : 2 * (max b 1) ^ 2 * (1 - s t) < 1 := ht
  have hs0 := h0 t
  have hs1 := h1 t
  have hq : 0 < 1 - s t ^ 2 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1.le)]
  have hsq := Real.sqrt_pos.mpr hq
  have hsq2 : Real.sqrt (1 - s t ^ 2) ^ 2 = 1 - s t ^ 2 := Real.sq_sqrt hq.le
  have hcq : (max b 1) ^ 2 * (1 - s t ^ 2) < 1 := by
    nlinarith [mul_nonneg (sq_nonneg (max b 1)) (sq_nonneg (1 - s t))]
  have hy : max b 1 * Real.sqrt (1 - s t ^ 2) ≤ 1 := by
    have hy0 : 0 ≤ max b 1 * Real.sqrt (1 - s t ^ 2) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hy2 : (max b 1 * Real.sqrt (1 - s t ^ 2)) ^ 2 < 1 := by
      rw [mul_pow, hsq2]; exact hcq
    nlinarith
  rw [le_div_iff₀ hsq]
  nlinarith [mul_le_mul_of_nonneg_right hbc hsq.le]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨⟨φ, hφ⟩, _, hwall, _⟩
  exact ⟨not_convex_of_false_vacuum w.V w.v φ w.v_localMin hφ,
    lorentz_tendsto w.wallSpeed w.wall_nonneg w.wall_subluminal hwall⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, ?_, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => by norm_num⟩, ?_⟩
  · unfold IsLocalMin IsMinFilter
    filter_upwards with x
    exact le_refl _
  · rintro ⟨_, h⟩
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.1 h 2).exists
    norm_num [lorentz] at ht
