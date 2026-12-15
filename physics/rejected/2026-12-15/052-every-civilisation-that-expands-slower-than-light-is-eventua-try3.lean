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

/-- A civilisation fills the ball of radius `R + u * T` at time `T`. These are the
nucleation events (time, place), after time `0`, whose single bubble covers the
whole of that ball at time `T`. -/
def engulf (w : World) (R u T : ℝ) : Set (ℝ × Space) :=
  {q | 0 < q.1 ∧ q.1 ≤ T ∧
    ∀ y : Space, ‖y‖ ≤ R + u * T → dist y q.2 ≤ radius w (T - q.1)}

/-- Poisson probability that at time `T` at least one bubble covers the whole
civilisation of initial radius `R` and expansion speed `u`. -/
def swallowProb (w : World) (R u T : ℝ) : ℝ :=
  1 - Real.exp (-(w.Γ * (evMeasure (engulf w R u T)).toReal))

/-- (1) At every expansion speed below light, the probability of being swallowed whole
by one bubble tends to `1`. (2) At light speed or above it is always `0`.
(3) It is at most `1/1000` as long as `(1 - u) * T` is at most `10 ^ 137` years. -/
def Result (w : World) : Prop :=
  (∀ R u : ℝ, 0 ≤ R → 0 ≤ u → u < 1 →
    Filter.Tendsto (fun T : ℝ => swallowProb w R u T) Filter.atTop (nhds 1)) ∧
  (∀ R u T : ℝ, 0 ≤ R → 1 ≤ u → swallowProb w R u T = 0) ∧
  (∀ R u T : ℝ, 0 ≤ R → 0 ≤ u → (1 - u) * T ≤ (10 : ℝ) ^ 137 →
    swallowProb w R u T ≤ 1 / 1000)

-- @@ Proof
open MeasureTheory

/-! ### Bubble radius -/

lemma radLint_le (w : World) (t : ℝ) :
    (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≤ ENNReal.ofReal t := by
  have h1 : (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≤
      ∫⁻ _x in Set.Ioc (0 : ℝ) t, (1 : ENNReal) := by
    apply lintegral_mono
    intro x
    calc ENNReal.ofReal (w.wallSpeed x) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (w.wall_subluminal x).le
      _ = 1 := ENNReal.ofReal_one
  have h2 : (∫⁻ _x in Set.Ioc (0 : ℝ) t, (1 : ENNReal)) = ENNReal.ofReal t := by
    rw [setLIntegral_const, Real.volume_Ioc, one_mul, sub_zero]
  exact h1.trans h2.le

lemma radLint_ne_top (w : World) (t : ℝ) :
    (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≠ ⊤ :=
  ((radLint_le w t).trans_lt ENNReal.ofReal_lt_top).ne

lemma radius_le (w : World) {t : ℝ} (ht : 0 ≤ t) : radius w t ≤ t := by
  unfold radius
  exact ENNReal.toReal_le_of_le_ofReal ht (radLint_le w t)

lemma radius_ge (w : World)
    (h : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, A ≤ t → c * (t - A) ≤ radius w t := by
  have hev : ∀ᶠ t in Filter.atTop, c < w.wallSpeed t := h (Ioi_mem_nhds hc)
  obtain ⟨A0, hA0⟩ := Filter.eventually_atTop.mp hev
  have hex : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, A ≤ x → c ≤ w.wallSpeed x :=
    ⟨max A0 0, le_max_right _ _, fun x hx => (hA0 x ((le_max_left _ _).trans hx)).le⟩
  obtain ⟨A, hA, hAw⟩ := hex
  refine ⟨A, hA, fun t _ => ?_⟩
  have h1 : ENNReal.ofReal (c * (t - A)) = ∫⁻ _x in Set.Ioc A t, ENNReal.ofReal c := by
    rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul hc0]
  have h2 : (∫⁻ _x in Set.Ioc A t, ENNReal.ofReal c) ≤
      ∫⁻ x in Set.Ioc A t, ENNReal.ofReal (w.wallSpeed x) :=
    setLIntegral_mono' measurableSet_Ioc
      (fun x hx => ENNReal.ofReal_le_ofReal (hAw x hx.1.le))
  have h3 : (∫⁻ x in Set.Ioc A t, ENNReal.ofReal (w.wallSpeed x)) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x) :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_left hA)
  have h4 := h1.le.trans (h2.trans h3)
  unfold radius
  exact (ENNReal.ofReal_le_iff_le_toReal (radLint_ne_top w t)).mp h4

lemma radius_le_slow (w : World) {u A : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A)
    (h : ∀ x : ℝ, A ≤ x → w.wallSpeed x ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    radius w t ≤ A + u * t := by
  have hut : 0 ≤ u * t := mul_nonneg hu ht
  have h1 : (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) A ∪ Set.Ioc A (A + t), ENNReal.ofReal (w.wallSpeed x) := by
    apply lintegral_mono_set
    intro x hx
    by_cases h1 : x ≤ A
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨not_le.mp h1, by linarith [hx.2]⟩
  have h2 : (∫⁻ x in Set.Ioc (0 : ℝ) A ∪ Set.Ioc A (A + t),
        ENNReal.ofReal (w.wallSpeed x)) ≤
      (∫⁻ x in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (w.wallSpeed x)) +
        ∫⁻ x in Set.Ioc A (A + t), ENNReal.ofReal (w.wallSpeed x) :=
    lintegral_union_le _ _ _
  have h3 : (∫⁻ x in Set.Ioc A (A + t), ENNReal.ofReal (w.wallSpeed x)) ≤
      ∫⁻ _x in Set.Ioc A (A + t), ENNReal.ofReal u :=
    setLIntegral_mono' measurableSet_Ioc
      (fun x hx => ENNReal.ofReal_le_ofReal (h x hx.1.le))
  have h4 : (∫⁻ _x in Set.Ioc A (A + t), ENNReal.ofReal u) = ENNReal.ofReal (u * t) := by
    rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_mul hu]
  have h5 : (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)) ≤
      ENNReal.ofReal (A + u * t) := by
    rw [ENNReal.ofReal_add hA hut]
    exact h1.trans (h2.trans (add_le_add (radLint_le w A) (h3.trans h4.le)))
  unfold radius
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hA hut) h5

/-! ### Geometry: the far side of the civilisation -/

lemma far_point (x : Space) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ y : Space, ‖y‖ ≤ ρ ∧ ρ + ‖x‖ ≤ dist y x := by
  by_cases h : x = 0
  · have hex : ∃ y : Space, ‖y‖ = ρ := by
      first
        | exact exists_norm_eq Space hρ
        | exact ⟨EuclideanSpace.single 0 ρ, by simp [abs_of_nonneg hρ]⟩
    obtain ⟨y, hy⟩ := hex
    refine ⟨y, hy.le, ?_⟩
    rw [h, norm_zero, dist_zero_right]
    linarith
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr h
    have hne : ‖x‖ ≠ 0 := hx.ne'
    have hc : ρ / ‖x‖ * ‖x‖ = ρ := by
      first
        | exact div_mul_cancel₀ ρ hne
        | field_simp
    have hq : 0 ≤ ρ / ‖x‖ := div_nonneg hρ hx.le
    have e0 : ‖-((ρ / ‖x‖) • x)‖ = ρ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hq, hc]
    have e1 : -((ρ / ‖x‖) • x) - x = -((ρ / ‖x‖ + 1) • x) := by
      rw [add_smul, one_smul, neg_add]
      exact sub_eq_add_neg _ _
    have e2 : dist (-((ρ / ‖x‖) • x)) x = ρ + ‖x‖ := by
      rw [dist_eq_norm, e1, norm_neg, norm_smul,
        Real.norm_of_nonneg (add_nonneg hq zero_le_one), add_mul, one_mul, hc]
    exact ⟨-((ρ / ‖x‖) • x), e0.le, e2.ge⟩

lemma engulf_bound (w : World) {R u T : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u)
    {s : ℝ} {x : Space} (hq : (s, x) ∈ engulf w R u T) :
    0 < s ∧ s ≤ T ∧ s + ‖x‖ ≤ (1 - u) * T := by
  have hq' : 0 < s ∧ s ≤ T ∧
      ∀ y : Space, ‖y‖ ≤ R + u * T → dist y x ≤ radius w (T - s) := hq
  obtain ⟨h0, hT, hy⟩ := hq'
  have hTp : 0 ≤ T := by linarith
  obtain ⟨y, hy1, hy2⟩ := far_point x (add_nonneg hR (mul_nonneg hu hTp))
  have h1 := hy y hy1
  have h2 : radius w (T - s) ≤ T - s := radius_le w (by linarith)
  refine ⟨h0, hT, ?_⟩
  have e : (1 - u) * T = T - u * T := by ring
  rw [e]
  linarith

lemma engulf_subset (w : World) {R u T : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) :
    engulf w R u T ⊆
      Set.Ioc (0 : ℝ) ((1 - u) * T) ×ˢ Metric.closedBall (0 : Space) ((1 - u) * T) := by
  rintro ⟨s, x⟩ hq
  obtain ⟨h0, _, h3⟩ := engulf_bound w hR hu hq
  have hx := norm_nonneg x
  have a1 : s ≤ (1 - u) * T := by linarith
  have a2 : ‖x‖ ≤ (1 - u) * T := by linarith
  exact Set.mk_mem_prod ⟨h0, a1⟩ (mem_closedBall_zero_iff.mpr a2)

/-! ### Four-volumes -/

lemma unitBall_le :
    (volume : Measure Space) (Metric.closedBall (0 : Space) 1) ≤ ENNReal.ofReal 10 := by
  have hpi : Real.pi * 4 / 3 ≤ 10 := by linarith [Real.pi_le_four]
  have hball : (volume : Measure Space) (Metric.closedBall (0 : Space) 1) =
      ENNReal.ofReal (Real.pi * 4 / 3) := by
    first
      | (rw [EuclideanSpace.volume_closedBall_fin_three]
         simp
         done)
      | (rw [Measure.addHaar_closedBall_eq_addHaar_ball,
           EuclideanSpace.volume_ball_fin_three]
         simp
         done)
      | (rw [EuclideanSpace.volume_closedBall]
         have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
           Real.mul_self_sqrt Real.pi_pos.le
         have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
         have hG : Real.Gamma ((Fintype.card (Fin 3) : ℝ) / 2 + 1) =
             3 / 4 * Real.sqrt Real.pi := by
           rw [Fintype.card_fin,
             show (((3 : ℕ) : ℝ) / 2 + 1) = (1 / 2 + 1) + 1 by norm_num,
             Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
             Real.Gamma_one_half_eq]
           ring
         have hv : Real.sqrt Real.pi ^ (Fintype.card (Fin 3)) /
             (3 / 4 * Real.sqrt Real.pi) = Real.pi * 4 / 3 := by
           rw [Fintype.card_fin, div_eq_iff (by positivity)]
           calc Real.sqrt Real.pi ^ 3
               = (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt Real.pi := by ring
             _ = Real.pi * 4 / 3 * (3 / 4 * Real.sqrt Real.pi) := by
                 rw [hs]
                 ring
         rw [hG, hv]
         simp
         done)
  rw [hball]
  exact ENNReal.ofReal_le_ofReal hpi

lemma box_le {a : ℝ} (ha : 0 ≤ a) :
    evMeasure (Set.Ioc (0 : ℝ) a ×ˢ Metric.closedBall (0 : Space) a) ≤
      ENNReal.ofReal (10 * a ^ 4) := by
  have h1 : evMeasure (Set.Ioc (0 : ℝ) a ×ˢ Metric.closedBall (0 : Space) a) =
      ENNReal.ofReal a * (ENNReal.ofReal (a ^ 3) *
        (volume : Measure Space) (Metric.ball (0 : Space) 1)) := by
    unfold evMeasure
    rw [Measure.prod_prod, Real.volume_Ioc, sub_zero,
      Measure.addHaar_closedBall _ _ ha, finrank_euclideanSpace_fin]
  have hb : (volume : Measure Space) (Metric.ball (0 : Space) 1) ≤ ENNReal.ofReal 10 :=
    (measure_mono Metric.ball_subset_closedBall).trans unitBall_le
  have h2 : ENNReal.ofReal a * (ENNReal.ofReal (a ^ 3) *
        (volume : Measure Space) (Metric.ball (0 : Space) 1)) ≤
      ENNReal.ofReal a * (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal 10) :=
    mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)
  have h3 : ENNReal.ofReal a * (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal 10) =
      ENNReal.ofReal (10 * a ^ 4) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg ha 3), ← ENNReal.ofReal_mul ha]
    congr 1
    ring
  exact h1.le.trans (h2.trans h3.le)

lemma engulf_le (w : World) {R u T : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u)
    (ha : 0 ≤ (1 - u) * T) :
    evMeasure (engulf w R u T) ≤ ENNReal.ofReal (10 * ((1 - u) * T) ^ 4) :=
  (measure_mono (engulf_subset w hR hu)).trans (box_le ha)

/-- Volume of the unit ball, as a real number. -/
def unitVol : ℝ := ((volume : Measure Space) (Metric.closedBall (0 : Space) 1)).toReal

lemma unitVol_pos : 0 < unitVol := by
  unfold unitVol
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Space) one_pos).ne'
    (unitBall_le.trans_lt ENNReal.ofReal_lt_top).ne

lemma thinBox_toReal {a : ℝ} (ha : 0 ≤ a) :
    (evMeasure (Set.Ioc (0 : ℝ) a ×ˢ Metric.closedBall (0 : Space) 1)).toReal =
      a * unitVol := by
  unfold evMeasure unitVol
  rw [Measure.prod_prod, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]

/-! ### Part 1: doom below light speed -/

lemma swallow_tendsto (w : World) (hΓ : 0 < w.Γ)
    (hwall : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1))
    {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hu1 : u < 1) :
    Filter.Tendsto (fun T : ℝ => swallowProb w R u T) Filter.atTop (nhds 1) := by
  have hd : 0 < 1 - u := by linarith
  obtain ⟨A, hA, hrad⟩ := radius_ge w hwall (c := u + 3 / 4 * (1 - u))
    (by linarith) (by linarith)
  have hsub : ∀ T : ℝ, 4 * (A + R) ≤ (1 - u) * T → 4 ≤ (1 - u) * T → 0 ≤ T →
      Set.Ioc (0 : ℝ) ((1 - u) * T / 4) ×ˢ Metric.closedBall (0 : Space) 1 ⊆
        engulf w R u T := by
    intro T h1 h2 hT
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ (1 - u) * T / 4 := hs.2
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have huT : 0 ≤ u * T := mul_nonneg hu hT
    have hexp : (1 - u) * T = T - u * T := by ring
    show 0 < s ∧ s ≤ T ∧
      ∀ y : Space, ‖y‖ ≤ R + u * T → dist y x ≤ radius w (T - s)
    refine ⟨hs0, by linarith, ?_⟩
    intro y hy
    have h3 : dist y x ≤ ‖y‖ + ‖x‖ := dist_le_norm_add_norm y x
    have h4 : A ≤ T - s := by linarith
    have h5 := hrad (T - s) h4
    have h7 : (u + 3 / 4 * (1 - u)) * (s + A) ≤ 1 * (s + A) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h8 : (u + 3 / 4 * (1 - u)) * (T - s - A) =
        u * T + 3 / 4 * ((1 - u) * T) - (u + 3 / 4 * (1 - u)) * (s + A) := by ring
    have h6 : R + u * T + 1 ≤ (u + 3 / 4 * (1 - u)) * (T - s - A) := by
      rw [h8]
      linarith
    linarith
  have hvol : ∀ T : ℝ, 4 * (A + R) ≤ (1 - u) * T → 4 ≤ (1 - u) * T → 0 ≤ T →
      (1 - u) * T / 4 * unitVol ≤ (evMeasure (engulf w R u T)).toReal := by
    intro T h1 h2 hT
    have hfin : evMeasure (engulf w R u T) ≠ ⊤ :=
      ((engulf_le w hR hu (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne
    have e := thinBox_toReal (a := (1 - u) * T / 4) (by linarith)
    exact e.ge.trans (ENNReal.toReal_mono hfin (measure_mono (hsub T h1 h2 hT)))
  have hk : 0 < w.Γ * ((1 - u) / 4 * unitVol) :=
    mul_pos hΓ (mul_pos (by linarith) unitVol_pos)
  have h0 : Filter.Tendsto (fun T : ℝ => T) Filter.atTop Filter.atTop := Filter.tendsto_id
  have hlin : Filter.Tendsto (fun T : ℝ => w.Γ * ((1 - u) * T / 4 * unitVol))
      Filter.atTop Filter.atTop :=
    (h0.const_mul_atTop hk).congr (fun T => by ring)
  have hbig : Filter.Tendsto
      (fun T : ℝ => w.Γ * (evMeasure (engulf w R u T)).toReal)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop (4 * (A + R) / (1 - u)),
      Filter.eventually_ge_atTop (4 / (1 - u)),
      Filter.eventually_ge_atTop (0 : ℝ)] with T h1 h2 h3
    have h1' : 4 * (A + R) ≤ (1 - u) * T := by
      have := (div_le_iff₀ hd).mp h1
      linarith
    have h2' : 4 ≤ (1 - u) * T := by
      have := (div_le_iff₀ hd).mp h2
      linarith
    exact mul_le_mul_of_nonneg_left (hvol T h1' h2' h3) hΓ.le
  have hexp := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hbig)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  rw [sub_zero] at h
  exact h

/-! ### Part 2: no engulfment at light speed -/

lemma prob_of_empty (w : World) {R u T : ℝ} (h : engulf w R u T = ∅) :
    swallowProb w R u T = 0 := by
  unfold swallowProb
  rw [h, measure_empty]
  simp

lemma engulf_empty_of_fast (w : World) {R u T : ℝ} (hR : 0 ≤ R) (hu : 1 ≤ u) :
    engulf w R u T = ∅ := by
  apply Set.subset_empty_iff.mp
  rintro ⟨s, x⟩ hq
  exfalso
  obtain ⟨h0, hT, h3⟩ := engulf_bound w hR (by linarith) hq
  have h4 : 0 ≤ (u - 1) * T := mul_nonneg (by linarith) (by linarith)
  have h5 : (1 - u) * T = -((u - 1) * T) := by ring
  rw [h5] at h3
  linarith [norm_nonneg x]

/-! ### Part 3: the safe period -/

lemma swallow_small (w : World)
    (h : ∃ τ : ℝ, 0 < τ ∧ w.Γ * τ ^ 4 = 1 ∧ (10 : ℝ) ^ 138 ≤ τ ∧ τ ≤ (10 : ℝ) ^ 140)
    {R u T : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hT : (1 - u) * T ≤ (10 : ℝ) ^ 137) :
    swallowProb w R u T ≤ 1 / 1000 := by
  obtain ⟨τ, _, he, hlo, _⟩ := h
  by_cases ha : 0 ≤ (1 - u) * T
  · have hv : (evMeasure (engulf w R u T)).toReal ≤ 10 * ((1 - u) * T) ^ 4 :=
      ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (engulf_le w hR hu ha)
    have e : (10 : ℝ) ^ 138 = 10 * (10 : ℝ) ^ 137 := by
      rw [show (138 : ℕ) = 137 + 1 from rfl, pow_succ]
      exact mul_comm _ _
    have h10 : (10 : ℝ) ^ 137 ≤ τ / 10 := by
      rw [e] at hlo
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm]
      exact hlo
    have hp : ((1 - u) * T) ^ 4 ≤ (τ / 10) ^ 4 :=
      pow_le_pow_left₀ ha (hT.trans h10) 4
    have hg1 : w.Γ * (10 * ((1 - u) * T) ^ 4) ≤ w.Γ * (10 * (τ / 10) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp (by norm_num)) w.Γ_nonneg
    have hg2 : w.Γ * (10 * (τ / 10) ^ 4) = (w.Γ * τ ^ 4) / 1000 := by ring
    rw [hg2, he] at hg1
    have hx : w.Γ * (evMeasure (engulf w R u T)).toReal ≤ 1 / 1000 :=
      (mul_le_mul_of_nonneg_left hv w.Γ_nonneg).trans hg1
    have hexp := Real.add_one_le_exp (-(w.Γ * (evMeasure (engulf w R u T)).toReal))
    unfold swallowProb
    linarith
  · have hempty : engulf w R u T = ∅ := by
      apply Set.subset_empty_iff.mp
      rintro ⟨s, x⟩ hq
      exfalso
      obtain ⟨h0, _, h3⟩ := engulf_bound w hR hu hq
      exact ha (by linarith [norm_nonneg x])
    rw [prob_of_empty w hempty]
    norm_num

/-! ### Main theorem -/

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨_, hΓ, hwall, hτ⟩ := hw
  exact ⟨fun R u hR hu hu1 => swallow_tendsto w hΓ hwall hR hu hu1,
    fun R u T hR hu => prob_of_empty w (engulf_empty_of_fast w hR hu),
    fun R u T hR hu hT => swallow_small w hτ hR hu hT⟩

/-! ### The hypothesis is needed -/

lemma not_doomed_of_zero (w : World) {R u : ℝ}
    (h0 : ∀ T : ℝ, swallowProb w R u T = 0)
    (h : Filter.Tendsto (fun T : ℝ => swallowProb w R u T) Filter.atTop (nhds 1)) :
    False := by
  have h2 : Filter.Tendsto (fun T : ℝ => swallowProb w R u T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr (fun T => (h0 T).symm)
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique h2 h
  norm_num at he

lemma rate_pos_of_result (w : World) (h : Result w) : 0 < w.Γ := by
  by_contra hn
  have hz : w.Γ = 0 := le_antisymm (not_lt.mp hn) w.Γ_nonneg
  refine not_doomed_of_zero w (R := 0) (u := 0) (fun T => ?_)
    (h.1 0 0 le_rfl le_rfl one_pos)
  unfold swallowProb
  rw [hz]
  simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  intro h
  have h1 := rate_pos_of_result _ h
  exact lt_irrefl (0 : ℝ) h1

/-- The Result gives back much of the wild claim: a lower-energy state exists, the
vacuum decays, and the wall speed exceeds every `c < 1` at arbitrarily late times. -/
theorem recovers (w : World) (h : Result w) :
    (∃ φ : ℝ, w.V φ < w.V w.v) ∧ 0 < w.Γ ∧
      ∀ c : ℝ, c < 1 → ∃ᶠ t in Filter.atTop, c < w.wallSpeed t := by
  have hΓ := rate_pos_of_result w h
  refine ⟨?_, hΓ, ?_⟩
  · by_contra hne
    have hmin : ∀ φ, w.V w.v ≤ w.V φ :=
      fun φ => not_lt.mp (fun hlt => hne ⟨φ, hlt⟩)
    exact hΓ.ne' (w.stable_noDecay hmin)
  · intro c hc
    by_contra hn
    have hn' : ∀ᶠ t in Filter.atTop, ¬ c < w.wallSpeed t := Filter.not_frequently.mp hn
    obtain ⟨A0, hA0⟩ := Filter.eventually_atTop.mp hn'
    have hex : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, A ≤ x → w.wallSpeed x ≤ max c 0 :=
      ⟨max A0 0, le_max_right _ _, fun x hx =>
        (not_lt.mp (hA0 x ((le_max_left _ _).trans hx))).trans (le_max_left _ _)⟩
    obtain ⟨A, hA, hslow⟩ := hex
    have hu0 : 0 ≤ max c 0 := le_max_right _ _
    have hu1 : max c 0 < 1 := max_lt hc one_pos
    generalize max c 0 = u at hslow hu0 hu1
    have hR : 0 ≤ A + 1 := by linarith
    refine not_doomed_of_zero w (R := A + 1) (u := u) (fun T => ?_)
      (h.1 (A + 1) u hR hu0 hu1)
    apply prob_of_empty
    apply Set.subset_empty_iff.mp
    rintro ⟨s, x⟩ hq
    exfalso
    have hq' : 0 < s ∧ s ≤ T ∧
        ∀ y : Space, ‖y‖ ≤ A + 1 + u * T → dist y x ≤ radius w (T - s) := hq
    obtain ⟨h0, hT, hy⟩ := hq'
    have hTp : 0 ≤ T := by linarith
    obtain ⟨y, hy1, hy2⟩ := far_point x (add_nonneg hR (mul_nonneg hu0 hTp))
    have h1 := hy y hy1
    have h2 : radius w (T - s) ≤ A + u * (T - s) :=
      radius_le_slow w hu0 hA hslow (by linarith)
    have h3 : u * (T - s) = u * T - u * s := by ring
    have h4 : 0 ≤ u * s := mul_nonneg hu0 h0.le
    rw [h3] at h2
    linarith [norm_nonneg x]
