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
/-- For every true-vacuum bubble wall trajectory `R` (starting at the nucleation point,
with velocity `wallSpeed`), the nucleation light-flash always arrives strictly before the
wall (`R t < t`), yet the warning time `t - R t` is a vanishing fraction of the elapsed time. -/
def Result (w : World) : Prop :=
  ∀ R : ℝ → ℝ, R 0 = 0 → (∀ t, HasDerivAt R (w.wallSpeed t) t) →
    (∀ t, 0 < t → R t < t) ∧
    Filter.Tendsto (fun t => (t - R t) / t) Filter.atTop (nhds 0)

-- @@ Proof
lemma lag_pos (w : World) (R : ℝ → ℝ) (hR0 : R 0 = 0)
    (hR : ∀ t, HasDerivAt R (w.wallSpeed t) t) (t : ℝ) (ht : 0 < t) : R t < t := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope R w.wallSpeed ht
    (fun x _ => (hR x).continuousAt.continuousWithinAt) (fun x _ => hR x)
  have h1 := w.wall_subluminal c
  rw [hc, hR0, sub_zero, sub_zero, div_lt_one ht] at h1
  exact h1

lemma growth (w : World) (R : ℝ → ℝ)
    (hR : ∀ t, HasDerivAt R (w.wallSpeed t) t) (a T t : ℝ) (hTt : T < t)
    (h : ∀ s, T ≤ s → a < w.wallSpeed s) : a * (t - T) ≤ R t - R T := by
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope R w.wallSpeed hTt
    (fun x _ => (hR x).continuousAt.continuousWithinAt) (fun x _ => hR x)
  have h1 := h c hc.1.le
  rw [hcs, lt_div_iff₀ (sub_pos.mpr hTt)] at h1
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw R hR0 hR
  obtain ⟨_, _, hlim, _⟩ := hw
  refine ⟨lag_pos w R hR0 hR, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hlim.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T0, hT0⟩ := hev
  refine ⟨max (max T0 1 + 1) (2 * |max T0 1 - R (max T0 1)| / ε + 1), fun t ht => ?_⟩
  have hT1 : (1 : ℝ) ≤ max T0 1 := le_max_right _ _
  have htT : max T0 1 < t :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) ht)
  have htpos : 0 < t := by linarith
  have hC : 2 * |max T0 1 - R (max T0 1)| / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have hgrow := growth w R hR (1 - ε / 2) (max T0 1) t htT
    (fun s hs => hT0 s (le_trans (le_max_left _ _) hs))
  have hlag := lag_pos w R hR0 hR t htpos
  have h' : 2 * |max T0 1 - R (max T0 1)| / ε < t := by linarith
  rw [div_lt_iff₀ hε] at h'
  have hCabs : max T0 1 - R (max T0 1) ≤ |max T0 1 - R (max T0 1)| := le_abs_self _
  have hεT : 0 < ε * max T0 1 := mul_pos hε (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) htpos.le),
    div_lt_iff₀ htpos]
  nlinarith [hgrow, hlag, h', hCabs, hεT]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => 0, 1, one_pos, isLocalMin_const, 0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => zero_lt_one⟩, ?_⟩
  intro hres
  have h2 := (hres (fun _ => (0 : ℝ)) rfl (fun t => hasDerivAt_const t (0 : ℝ))).2
  have h1 : Filter.Tendsto (fun t : ℝ => (t - (fun _ => (0 : ℝ)) t) / t)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    show (1 : ℝ) = (t - 0) / t
    rw [sub_zero, div_self ht.ne']
  exact one_ne_zero (tendsto_nhds_unique h1 h2)
