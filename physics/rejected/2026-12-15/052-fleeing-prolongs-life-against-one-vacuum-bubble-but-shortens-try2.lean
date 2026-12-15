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
open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Radius of a bubble a time `t` after its nucleation: the integral of the wall speed. -/
def radius (w : World) (t : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)).toReal

/-- Four-volume on space-time (time, position). -/
def evMeasure : Measure (ℝ × Space) :=
  (volume : Measure ℝ).prod (volume : Measure Space)

/-- Nucleation events (after time `0`) whose bubble has touched a traveller on the
route `γ` at some moment up to time `T`. -/
def lethal (w : World) (γ : ℝ → Space) (T : ℝ) : Set (ℝ × Space) :=
  {q | 0 < q.1 ∧ ∃ t : ℝ, q.1 ≤ t ∧ t ≤ T ∧ dist q.2 (γ t) ≤ radius w (t - q.1)}

/-- Poisson probability that the traveller on route `γ` is still untouched at time `T`. -/
def survival (w : World) (γ : ℝ → Space) (T : ℝ) : ℝ :=
  Real.exp (-(w.Γ * (evMeasure (lethal w γ T)).toReal))

/-- Mean time lived, as measured on the traveller's own clock: the integral of the
survival probability against the proper time `sqrt (1 - speed ^ 2) dt`. -/
def ownLife (w : World) (γ : ℝ → Space) : ENNReal :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (survival w γ t * Real.sqrt (1 - ‖deriv γ t‖ ^ 2))

/-- The route of somebody who stays at rest. -/
def home : ℝ → Space := fun _ => 0

/-- (1) Life expectancy at rest is finite. (2) Any route with speed at least `u` has mean
own lifetime at most `sqrt (1 - u ^ 2)` times that at rest, and strictly less if `0 < u`.
(3) Against a single bubble nucleated at distance `d`, running straight away at speed `u`
postpones the end, on the runner's clock, from about `d` to about
`sqrt ((1 + u) / (1 - u)) * d`, and no further. -/
def Result (w : World) : Prop :=
  ownLife w home ≠ ⊤ ∧
  (∀ γ : ℝ → Space, (∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) →
    ∀ u : ℝ, 0 ≤ u →
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))), u ≤ ‖deriv γ t‖) →
      ownLife w γ ≤ ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ownLife w home ∧
      (0 < u → ownLife w γ < ownLife w home)) ∧
  (∀ u k : ℝ, 0 ≤ u → u < 1 →
    (k < Real.sqrt ((1 + u) / (1 - u)) →
      ∀ d p : ℝ, 0 < d → 0 ≤ p → p ≤ k * d →
        radius w (p / Real.sqrt (1 - u ^ 2)) < d + u * (p / Real.sqrt (1 - u ^ 2))) ∧
    (Real.sqrt ((1 + u) / (1 - u)) < k →
      ∀ᶠ d : ℝ in Filter.atTop,
        d + u * (k * d / Real.sqrt (1 - u ^ 2)) <
          radius w (k * d / Real.sqrt (1 - u ^ 2))))

-- @@ Proof
open MeasureTheory

lemma radius_lint_le (w : World) (t : ℝ) :
    (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≤ ENNReal.ofReal t := by
  calc (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x))
      ≤ ∫⁻ _x in Set.Ioc (0 : ℝ) t, (1 : ENNReal) :=
        lintegral_mono (fun x => ENNReal.ofReal_le_one.2 (w.wall_subluminal x).le)
    _ = ENNReal.ofReal t := by
        first
          | rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
          | simp

lemma radius_lint_ne_top (w : World) (t : ℝ) :
    (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (radius_lint_le w t)

lemma radius_le (w : World) {t : ℝ} (ht : 0 ≤ t) : radius w t ≤ t :=
  ENNReal.toReal_le_of_le_ofReal ht (radius_lint_le w t)

lemma radius_mono (w : World) {s t : ℝ} (h : s ≤ t) : radius w s ≤ radius w t :=
  ENNReal.toReal_mono (radius_lint_ne_top w t)
    (lintegral_mono_set (Set.Ioc_subset_Ioc_right h))

lemma radius_lower (w : World)
    (hw : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t : ℝ, N ≤ t → c * (t - N) ≤ radius w t := by
  have hev : ∀ᶠ t in Filter.atTop, c < w.wallSpeed t := hw.eventually (lt_mem_nhds hc1)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N0 0, le_max_right _ _, ?_⟩
  intro t _
  have hbound : ENNReal.ofReal (c * (t - max N0 0)) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x) := by
    calc ENNReal.ofReal (c * (t - max N0 0))
        = ∫⁻ _x in Set.Ioc (max N0 0) t, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul hc0]
      _ ≤ ∫⁻ x in Set.Ioc (max N0 0) t, ENNReal.ofReal (w.wallSpeed x) :=
          setLIntegral_mono' measurableSet_Ioc (fun x hx =>
            ENNReal.ofReal_le_ofReal
              (hN0 x (le_trans (le_max_left N0 0) hx.1.le)).le)
      _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x) :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_left (le_max_right N0 0))
  exact (ENNReal.ofReal_le_iff_le_toReal (radius_lint_ne_top w t)).1 hbound

lemma lethal_subset (w : World) (γ : ℝ → Space)
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) (T : ℝ) :
    lethal w γ T ⊆ Set.Ioc (0 : ℝ) T ×ˢ Metric.closedBall (γ 0) (2 * T) := by
  rintro ⟨s, x⟩ ⟨hs, t, hst, htT, hd⟩
  have hs' : 0 < s := hs
  have hst' : s ≤ t := hst
  have hd' : dist x (γ t) ≤ radius w (t - s) := hd
  have h1 : radius w (t - s) ≤ t - s := radius_le w (by linarith)
  have h2 : dist (γ t) (γ 0) ≤ t := by
    have h := hγ t 0
    rw [sub_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] at h
    exact h
  have hb : dist x (γ 0) ≤ 2 * T := by
    have h := dist_triangle x (γ t) (γ 0)
    linarith
  exact Set.mem_prod.2
    ⟨Set.mem_Ioc.2 ⟨hs', le_trans hst' htT⟩, Metric.mem_closedBall.2 hb⟩

lemma lethal_ne_top (w : World) (γ : ℝ → Space)
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) (T : ℝ) :
    evMeasure (lethal w γ T) ≠ ⊤ := by
  have hfin : evMeasure (Set.Ioc (0 : ℝ) T ×ˢ Metric.closedBall (γ 0) (2 * T)) ≠ ⊤ := by
    unfold evMeasure
    rw [Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  exact ne_top_of_le_ne_top hfin (measure_mono (lethal_subset w γ hγ T))

lemma home_route : ∀ s t : ℝ, dist (home s) (home t) ≤ |s - t| := by
  intro s t
  have h : dist (home s) (home t) = 0 := dist_self (0 : Space)
  rw [h]
  exact abs_nonneg _

/-- Translating the lethal set of somebody at rest fits it into that of any traveller. -/
lemma lethal_home_le (w : World) (γ : ℝ → Space) (T : ℝ) :
    evMeasure (lethal w home T) ≤ evMeasure (lethal w γ T) := by
  haveI : evMeasure.IsAddLeftInvariant := by
    unfold evMeasure
    infer_instance
  have hsub : lethal w home T ⊆
      (fun q : ℝ × Space => ((0 : ℝ), γ T) + q) ⁻¹' (lethal w γ T) := by
    rintro ⟨s, x⟩ ⟨hs, t, hst, htT, hd⟩
    have hs' : 0 < s := hs
    have hst' : s ≤ t := hst
    have hd' : dist x (0 : Space) ≤ radius w (t - s) := hd
    have hr : radius w (t - s) ≤ radius w (T - s) := radius_mono w (by linarith)
    have key : dist (γ T + x) (γ T) ≤ radius w (T - (0 + s)) := by
      have e1 : T - (0 + s) = T - s := by ring
      have e2 : dist (γ T + x) (γ T) = dist x (0 : Space) := by
        rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right]
      rw [e1, e2]
      exact hd'.trans hr
    have h0 : (0 : ℝ) < 0 + s := by linarith
    have h1 : 0 + s ≤ T := by linarith
    show (0 : ℝ) < 0 + s ∧ ∃ t' : ℝ, 0 + s ≤ t' ∧ t' ≤ T ∧
      dist (γ T + x) (γ t') ≤ radius w (t' - (0 + s))
    exact ⟨h0, T, h1, le_refl T, key⟩
  calc evMeasure (lethal w home T)
      ≤ evMeasure ((fun q : ℝ × Space => ((0 : ℝ), γ T) + q) ⁻¹' (lethal w γ T)) :=
        measure_mono hsub
    _ = evMeasure (lethal w γ T) := measure_preimage_add evMeasure _ _

lemma survival_le_home (w : World) (γ : ℝ → Space)
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) (T : ℝ) :
    survival w γ T ≤ survival w home T := by
  unfold survival
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (lethal_ne_top w γ hγ T) (lethal_home_le w γ T)) w.Γ_nonneg))

lemma survival_pos (w : World) (γ : ℝ → Space) (T : ℝ) : 0 < survival w γ T :=
  Real.exp_pos _

lemma ownLife_home (w : World) :
    ownLife w home = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survival w home t) := by
  have h : ∀ t : ℝ, survival w home t * Real.sqrt (1 - ‖deriv home t‖ ^ 2)
      = survival w home t := by
    intro t
    have h0 : deriv home t = 0 := deriv_const t (0 : Space)
    rw [h0, norm_zero]
    simp
  unfold ownLife
  simp only [h]

lemma route_le (w : World) (γ : ℝ → Space)
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) {u : ℝ} (hu : 0 ≤ u)
    (hsp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))), u ≤ ‖deriv γ t‖) :
    ownLife w γ ≤ ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ownLife w home := by
  have hpt : ∀ t : ℝ, u ≤ ‖deriv γ t‖ →
      ENNReal.ofReal (survival w γ t * Real.sqrt (1 - ‖deriv γ t‖ ^ 2)) ≤
      ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ENNReal.ofReal (survival w home t) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : u ^ 2 ≤ ‖deriv γ t‖ ^ 2 := pow_le_pow_left₀ hu ht 2
    have hrt : Real.sqrt (1 - ‖deriv γ t‖ ^ 2) ≤ Real.sqrt (1 - u ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    calc survival w γ t * Real.sqrt (1 - ‖deriv γ t‖ ^ 2)
        ≤ survival w home t * Real.sqrt (1 - u ^ 2) :=
          mul_le_mul (survival_le_home w γ hγ t) hrt (Real.sqrt_nonneg _)
            (survival_pos w home t).le
      _ = Real.sqrt (1 - u ^ 2) * survival w home t := mul_comm _ _
  calc ownLife w γ
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ENNReal.ofReal (survival w home t) := by
        unfold ownLife
        exact lintegral_mono_ae (hsp.mono hpt)
    _ = ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survival w home t) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ownLife w home := by
        rw [ownLife_home]

lemma home_ne_top (w : World) (hΓ : 0 < w.Γ)
    (hw : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    ownLife w home ≠ ⊤ := by
  obtain ⟨N, hN, hr⟩ := radius_lower w hw (c := 1 / 2) (by norm_num) (by norm_num)
  have hb : (volume : Measure Space) (Metric.closedBall (0 : Space) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  obtain ⟨b, hb0, hbeq⟩ : ∃ b : ℝ, 0 < b ∧
      ENNReal.ofReal b = (volume : Measure Space) (Metric.closedBall (0 : Space) 1) :=
    ⟨_, ENNReal.toReal_pos
      (Metric.measure_closedBall_pos (volume : Measure Space) (0 : Space) one_pos).ne' hb,
      ENNReal.ofReal_toReal hb⟩
  have hvol : ∀ T : ℝ,
      (T - (N + 2)) * b ≤ (evMeasure (lethal w home T)).toReal := by
    intro T
    refine (ENNReal.ofReal_le_iff_le_toReal (lethal_ne_top w home home_route T)).1 ?_
    rw [ENNReal.ofReal_mul' hb0.le, hbeq]
    have hsub : Set.Ioc (0 : ℝ) (T - (N + 2)) ×ˢ Metric.closedBall (0 : Space) 1 ⊆
        lethal w home T := by
      rintro ⟨s, x⟩ hq
      obtain ⟨h1, h2⟩ := Set.mem_prod.1 hq
      have h1a : 0 < s := h1.1
      have h1b : s ≤ T - (N + 2) := h1.2
      have h2' : dist x (0 : Space) ≤ 1 := Metric.mem_closedBall.1 h2
      have h3 := hr (T - s) (by linarith)
      have h4 : dist x (0 : Space) ≤ radius w (T - s) := by linarith
      have h5 : s ≤ T := by linarith
      exact ⟨h1a, T, h5, le_refl T, h4⟩
    calc ENNReal.ofReal (T - (N + 2)) *
          (volume : Measure Space) (Metric.closedBall (0 : Space) 1)
        = evMeasure (Set.Ioc (0 : ℝ) (T - (N + 2)) ×ˢ
            Metric.closedBall (0 : Space) 1) := by
          unfold evMeasure
          rw [Measure.prod_prod, Real.volume_Ioc, sub_zero]
      _ ≤ evMeasure (lethal w home T) := measure_mono hsub
  have ha : 0 < w.Γ * b := mul_pos hΓ hb0
  have hS : ∀ T : ℝ, survival w home T ≤
      Real.exp (w.Γ * b * (N + 2)) * Real.exp (-(w.Γ * b) * T) := by
    intro T
    unfold survival
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left (hvol T) hΓ.le
    nlinarith [h]
  have h1 : Integrable (fun x : ℝ => Real.exp (-(w.Γ * b) * x))
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    exp_neg_integrableOn_Ioi 0 ha
  have h2 := (h1.const_mul (Real.exp (w.Γ * b * (N + 2)))).lintegral_lt_top
  rw [ownLife_home]
  exact ne_top_of_le_ne_top h2.ne
    (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hS t)))

lemma home_ne_zero (w : World) : ownLife w home ≠ 0 := by
  rw [ownLife_home]
  intro h0
  have hmono : ∀ t ∈ Set.Ioc (0 : ℝ) 1, survival w home 1 ≤ survival w home t := by
    intro t ht
    have hsub : lethal w home t ⊆ lethal w home 1 := by
      rintro q ⟨hs, r, h1, h2, h3⟩
      exact ⟨hs, r, h1, h2.trans ht.2, h3⟩
    unfold survival
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (lethal_ne_top w home home_route 1) (measure_mono hsub))
      w.Γ_nonneg))
  have h1 : ENNReal.ofReal (survival w home 1) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survival w home t) := by
    calc ENNReal.ofReal (survival w home 1)
        = ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (survival w home 1) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (survival w home t) :=
          setLIntegral_mono' measurableSet_Ioc
            (fun t ht => ENNReal.ofReal_le_ofReal (hmono t ht))
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survival w home t) :=
          lintegral_mono_set Set.Ioc_subset_Ioi_self
  rw [h0] at h1
  have h2 : 0 < ENNReal.ofReal (survival w home 1) :=
    ENNReal.ofReal_pos.2 (survival_pos w home 1)
  exact absurd h1 (not_le.2 h2)

lemma strict_of_factor {A h : ENNReal} {r : ℝ} (hA : A ≤ ENNReal.ofReal r * h)
    (hr : r < 1) (h0 : h ≠ 0) (ht : h ≠ ⊤) : A < h := by
  have hp : 0 < h.toReal := ENNReal.toReal_pos h0 ht
  refine lt_of_le_of_lt hA ?_
  calc ENNReal.ofReal r * h = ENNReal.ofReal (r * h.toReal) := by
        rw [ENNReal.ofReal_mul' hp.le, ENNReal.ofReal_toReal ht]
    _ < ENNReal.ofReal h.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hp).2 (by nlinarith [mul_pos (sub_pos.2 hr) hp])
    _ = h := ENNReal.ofReal_toReal ht

lemma doppler_eq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.sqrt ((1 + u) / (1 - u)) = Real.sqrt (1 - u ^ 2) / (1 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have h3 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h2 : (1 + u) / (1 - u) = (1 - u ^ 2) / (1 - u) ^ 2 := by
    have e1 : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    have e2 : (1 - u) ^ 2 = (1 - u) * (1 - u) := by ring
    rw [e1, e2, mul_div_mul_right _ _ h1.ne']
  rw [h2, Real.sqrt_div h3, Real.sqrt_sq h1.le]

lemma chase_ahead (w : World) {u k d p g : ℝ} (hu1 : u < 1) (hg : 0 < g)
    (hk : k < g / (1 - u)) (hd : 0 < d) (hp : 0 ≤ p) (hpk : p ≤ k * d) :
    radius w (p / g) < d + u * (p / g) := by
  have h1 : 0 < 1 - u := by linarith
  have hg' : g ≠ 0 := hg.ne'
  have hk' : k * (1 - u) < g := (lt_div_iff₀ h1).1 hk
  have hT0 : 0 ≤ p / g := div_nonneg hp hg.le
  have hTg : p / g * g = p := by
    first
      | exact div_mul_cancel₀ p hg'
      | field_simp
  have h2 := radius_le w hT0
  have h3 : p / g * (1 - u) < d := by
    have h4 : p * (1 - u) ≤ k * d * (1 - u) := mul_le_mul_of_nonneg_right hpk h1.le
    have h5 : k * (1 - u) * d < g * d := mul_lt_mul_of_pos_right hk' hd
    have h6 : k * d * (1 - u) = k * (1 - u) * d := by ring
    refine lt_of_mul_lt_mul_left ?_ hg.le
    calc g * (p / g * (1 - u)) = p / g * g * (1 - u) := by ring
      _ = p * (1 - u) := by rw [hTg]
      _ < g * d := by linarith
  have h7 : p / g * (1 - u) = p / g - u * (p / g) := by ring
  linarith

lemma chase_caught (w : World)
    (hw : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1))
    {u k g : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hg : 0 < g) (hk : g / (1 - u) < k) :
    ∀ᶠ d : ℝ in Filter.atTop, d + u * (k * d / g) < radius w (k * d / g) := by
  have h1 : 0 < 1 - u := by linarith
  have hg' : g ≠ 0 := hg.ne'
  have hk0 : 0 < k := lt_trans (div_pos hg h1) hk
  have hk' : g < k * (1 - u) := (div_lt_iff₀ h1).1 hk
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = k / g := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [haeq]
    exact div_pos hk0 hg
  have hag : a * g = k := by
    rw [haeq]
    first
      | exact div_mul_cancel₀ k hg'
      | field_simp
  have ha1 : 1 < (1 - u) * a := by
    refine lt_of_mul_lt_mul_left ?_ hg.le
    calc g * 1 = g := mul_one g
      _ < k * (1 - u) := hk'
      _ = a * g * (1 - u) := by rw [hag]
      _ = g * ((1 - u) * a) := by ring
  have hinv : 1 / a < 1 - u := (div_lt_iff₀ ha).2 ha1
  have hinv0 : 0 < 1 / a := div_pos one_pos ha
  obtain ⟨c, hc1, hc2⟩ := exists_between (show u + 1 / a < 1 by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hca : 1 < (c - u) * a := (div_lt_iff₀ ha).1 (by linarith)
  have hm : 0 < (c - u) * a - 1 := by linarith
  obtain ⟨N, _, hr⟩ := radius_lower w hw hc0 hc2
  filter_upwards [Filter.eventually_gt_atTop (c * N / ((c - u) * a - 1)),
    Filter.eventually_ge_atTop (N / a)] with d hd1 hd2
  have e1 : c * N < d * ((c - u) * a - 1) := (div_lt_iff₀ hm).1 hd1
  have e2 : N ≤ d * a := (div_le_iff₀ ha).1 hd2
  have hT : k * d / g = a * d := by
    rw [haeq]
    ring
  rw [hT]
  have e3 := hr (a * d) (by linarith [mul_comm a d])
  have e4 : c * (a * d - N) - (d + u * (a * d)) = d * ((c - u) * a - 1) - c * N := by ring
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, hΓ, hwall, _⟩
  have hfin : ownLife w home ≠ ⊤ := home_ne_top w hΓ hwall
  refine ⟨hfin, ?_, ?_⟩
  · intro γ hγ u hu hsp
    have hle := route_le w γ hγ hu hsp
    refine ⟨hle, ?_⟩
    intro hupos
    have hr : Real.sqrt (1 - u ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      have h := pow_pos hupos 2
      linarith
    exact strict_of_factor hle hr (home_ne_zero w) hfin
  · intro u k hu0 hu1
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    have hg : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 hpos
    rw [doppler_eq hu0 hu1]
    refine ⟨?_, ?_⟩
    · intro hk d p hd hp hpk
      exact chase_ahead w hu1 hg hk hd hp hpk
    · intro hk
      exact chase_caught w hwall hu0 hu1 hg hk

/-- A world whose vacuum never decays. -/
def calmWorld : World where
  V := fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4
  v := 1
  v_pos := one_pos
  v_localMin := toyPot_localMin
  Γ := 0
  Γ_nonneg := le_refl 0
  stable_noDecay := fun _ => rfl
  wallSpeed := fun t => 1 - (1 + t ^ 2)⁻¹
  wall_nonneg := toyWall_nonneg
  wall_subluminal := toyWall_lt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨calmWorld, fun h => h.1 ?_⟩
  have hΓ : calmWorld.Γ = 0 := rfl
  have hS : ∀ t : ℝ, survival calmWorld home t = 1 := by
    intro t
    unfold survival
    rw [hΓ, zero_mul, neg_zero, Real.exp_zero]
  rw [ownLife_home]
  simp only [hS]
  simp
