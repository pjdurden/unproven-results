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
/-- Physical distance (measured at nucleation) from which a bubble wall gets to a given
comoving observer within time `u`, when space expands exponentially at Hubble rate `H`. -/
def reach (w : World) (H u : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioc (0 : ℝ) u,
    ENNReal.ofReal (w.wallSpeed x * Real.exp (-(H * x)))).toReal

/-- Four-volume of the nucleation events, after time `0`, whose bubbles have engulfed a
given comoving observer by time `t`. -/
def engulfVol (w : World) (H t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, 4 * Real.pi / 3 * (reach w H (t - s)) ^ 3

/-- Poisson probability that a comoving observer is still in the old vacuum at time `t`. -/
def survival (w : World) (H t : ℝ) : ℝ :=
  Real.exp (-(w.Γ * engulfVol w H t))

/-- Expected physical volume still in the old vacuum at time `t`, per unit initial volume. -/
def falseVolume (w : World) (H t : ℝ) : ℝ :=
  Real.exp (3 * H * t) * survival w H t

/-- Every observer is eventually engulfed; nevertheless the old vacuum grows without bound
if `H ≥ 10^(-137)` per year, while for slow enough expansion it disappears. -/
def Result (w : World) : Prop :=
  (∀ H : ℝ, 0 < H → Filter.Tendsto (survival w H) Filter.atTop (nhds 0)) ∧
  (∀ H : ℝ, 1 / (10 : ℝ) ^ 137 ≤ H →
    Filter.Tendsto (falseVolume w H) Filter.atTop Filter.atTop) ∧
  (∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, 0 < H → H < H₀ →
    Filter.Tendsto (falseVolume w H) Filter.atTop (nhds 0))

-- @@ Proof
lemma int_exp (H : ℝ) (hH : 0 < H) (a b : ℝ) :
    (∫ x in a..b, Real.exp (-(H * x))) =
      (Real.exp (-(H * a)) - Real.exp (-(H * b))) / H := by
  have hne : H ≠ 0 := hH.ne'
  have hc : Continuous (fun x : ℝ => Real.exp (-(H * x))) := by fun_prop
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(Real.exp (-(H * y))) / H) (Real.exp (-(H * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(H * y)) (-(H * 1)) x := by
      have h0 := (hasDerivAt_id' x).const_mul H
      exact h0.neg
    have h2 := (h1.exp.neg).div_const H
    have e : -(Real.exp (-(H * x)) * (-(H * 1))) / H = Real.exp (-(H * x)) := by
      rw [div_eq_iff hne]
      ring
    exact h2.congr_deriv e
  have h : (∫ x in a..b, Real.exp (-(H * x))) =
      -(Real.exp (-(H * b))) / H - -(Real.exp (-(H * a))) / H :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)
  rw [h]
  ring

lemma lint_exp (H : ℝ) (hH : 0 < H) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (Real.exp (-(H * x)))) =
      ENNReal.ofReal ((Real.exp (-(H * a)) - Real.exp (-(H * b))) / H) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-(H * x))) := by fun_prop
  have hint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(H * x)))
      (MeasureTheory.volume.restrict (Set.Ioc a b)) := hc.integrableOn_Ioc
  have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (-(H * x))).le))
  calc (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (Real.exp (-(H * x))))
      = ENNReal.ofReal (∫ x in Set.Ioc a b, Real.exp (-(H * x))) := h1.symm
    _ = ENNReal.ofReal ((Real.exp (-(H * a)) - Real.exp (-(H * b))) / H) := by
        rw [← intervalIntegral.integral_of_le hab, int_exp H hH a b]

/-- Extended-real version of `reach`. -/
def reachE (w : World) (H u : ℝ) : ENNReal :=
  ∫⁻ x in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (w.wallSpeed x * Real.exp (-(H * x)))

lemma reachE_mono (w : World) (H : ℝ) {a b : ℝ} (h : a ≤ b) :
    reachE w H a ≤ reachE w H b :=
  MeasureTheory.lintegral_mono_set (Set.Ioc_subset_Ioc_right h)

lemma reachE_le_aux (w : World) {H : ℝ} (hH : 0 < H) {u : ℝ} (hu : 0 ≤ u) :
    reachE w H u ≤ ENNReal.ofReal (1 / H) := by
  calc reachE w H u
      ≤ ∫⁻ x in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (Real.exp (-(H * x))) :=
        MeasureTheory.lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (Real.exp_pos _).le (w.wall_subluminal x).le))
    _ = ENNReal.ofReal ((Real.exp (-(H * 0)) - Real.exp (-(H * u))) / H) :=
        lint_exp H hH hu
    _ ≤ ENNReal.ofReal (1 / H) := by
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_div_iff_of_pos_right hH).2
        have h0 : Real.exp (-(H * 0)) = 1 := by simp
        have h1 := Real.exp_pos (-(H * u))
        linarith

lemma reachE_le (w : World) {H : ℝ} (hH : 0 < H) (u : ℝ) :
    reachE w H u ≤ ENNReal.ofReal (1 / H) :=
  (reachE_mono w H (le_max_left u 0)).trans (reachE_le_aux w hH (le_max_right u 0))

lemma reachE_ne_top (w : World) {H : ℝ} (hH : 0 < H) (u : ℝ) :
    reachE w H u ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (reachE_le w hH u)

lemma reach_eq (w : World) (H u : ℝ) : reach w H u = (reachE w H u).toReal := rfl

lemma reach_nonneg (w : World) (H u : ℝ) : 0 ≤ reach w H u := by
  rw [reach_eq]
  exact ENNReal.toReal_nonneg

lemma reach_le (w : World) {H : ℝ} (hH : 0 < H) (u : ℝ) : reach w H u ≤ 1 / H := by
  rw [reach_eq]
  exact ENNReal.toReal_le_of_le_ofReal (one_div_pos.2 hH).le (reachE_le w hH u)

lemma reach_mono (w : World) {H : ℝ} (hH : 0 < H) {a b : ℝ} (h : a ≤ b) :
    reach w H a ≤ reach w H b := by
  rw [reach_eq, reach_eq]
  exact ENNReal.toReal_mono (reachE_ne_top w hH b) (reachE_mono w H h)

lemma reach_lower_aux (w : World) {H : ℝ} (hH : 0 < H) {T U : ℝ} (hT : 0 ≤ T)
    (hTU : T ≤ U) (hv : ∀ x, T ≤ x → 1 / 2 ≤ w.wallSpeed x) :
    1 / 2 * ((Real.exp (-(H * T)) - Real.exp (-(H * U))) / H) ≤ reach w H U := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [reach_eq]
  apply (ENNReal.ofReal_le_iff_le_toReal (reachE_ne_top w hH U)).1
  calc ENNReal.ofReal (1 / 2 * ((Real.exp (-(H * T)) - Real.exp (-(H * U))) / H))
      = ENNReal.ofReal (1 / 2) *
          ENNReal.ofReal ((Real.exp (-(H * T)) - Real.exp (-(H * U))) / H) :=
        ENNReal.ofReal_mul h12
    _ = ENNReal.ofReal (1 / 2) *
          ∫⁻ x in Set.Ioc T U, ENNReal.ofReal (Real.exp (-(H * x))) := by
        rw [lint_exp H hH hTU]
    _ = ∫⁻ x in Set.Ioc T U,
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(H * x))) :=
        (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in Set.Ioc T U,
          ENNReal.ofReal (w.wallSpeed x * Real.exp (-(H * x))) := by
        apply MeasureTheory.setLIntegral_mono' measurableSet_Ioc
        intro x hx
        show ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(H * x))) ≤
          ENNReal.ofReal (w.wallSpeed x * Real.exp (-(H * x)))
        rw [← ENNReal.ofReal_mul h12]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hv x hx.1.le) (Real.exp_pos _).le)
    _ ≤ reachE w H U :=
        MeasureTheory.lintegral_mono_set (Set.Ioc_subset_Ioc_left hT)

lemma exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-1)).le
  linarith

lemma reach_lower (w : World) {H : ℝ} (hH : 0 < H) {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ x, T ≤ x → 1 / 2 ≤ w.wallSpeed x) :
    Real.exp (-(H * T)) / (4 * H) ≤ reach w H (T + 1 / H) := by
  have hpos : 0 < 1 / H := one_div_pos.2 hH
  have h := reach_lower_aux w hH hT (by linarith : T ≤ T + 1 / H) hv
  have hc : H * (1 / H) = 1 := mul_one_div_cancel hH.ne'
  have e1 : Real.exp (-(H * (T + 1 / H))) = Real.exp (-(H * T)) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination (-1 : ℝ) * hc
  rw [e1] at h
  refine le_trans ?_ h
  have hA := Real.exp_pos (-(H * T))
  have he := exp_neg_one_le
  generalize Real.exp (-(H * T)) = A at hA ⊢
  generalize Real.exp (-1) = e at he ⊢
  have e2 : 1 / 2 * ((A - A * e) / H) - A / (4 * H) = (A * (1 / 2 - e) / 2) / H := by
    ring
  have h5 : 0 ≤ (A * (1 / 2 - e) / 2) / H := by
    apply div_nonneg _ hH.le
    have := mul_nonneg hA.le (sub_nonneg.2 he)
    linarith
  linarith

/-- Integrand of `engulfVol`. -/
def dens (w : World) (H t s : ℝ) : ℝ := 4 * Real.pi / 3 * (reach w H (t - s)) ^ 3

lemma c_nonneg : (0 : ℝ) ≤ 4 * Real.pi / 3 := by
  have := Real.pi_pos
  positivity

lemma c_pos : (0 : ℝ) < 4 * Real.pi / 3 := by
  have := Real.pi_pos
  positivity

lemma dens_integrable (w : World) {H : ℝ} (hH : 0 < H) (t a b : ℝ) :
    IntervalIntegrable (dens w H t) MeasureTheory.volume a b := by
  have ha : Antitone (dens w H t) := by
    intro s s' hs
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (reach_nonneg w H _) (reach_mono w hH (by linarith)) 3) c_nonneg
  exact ha.intervalIntegrable

lemma vol_upper (w : World) {H : ℝ} (hH : 0 < H) {t : ℝ} (ht : 0 ≤ t) :
    engulfVol w H t ≤ 4 * Real.pi / 3 * (1 / H) ^ 3 * t := by
  have h : (∫ s in (0 : ℝ)..t, dens w H t s) ≤
      ∫ _s in (0 : ℝ)..t, 4 * Real.pi / 3 * (1 / H) ^ 3 :=
    intervalIntegral.integral_mono_on ht (dens_integrable w hH t 0 t)
      (continuous_const.intervalIntegrable 0 t)
      (fun s _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (reach_nonneg w H _) (reach_le w hH _) 3) c_nonneg)
  calc engulfVol w H t ≤ ∫ _s in (0 : ℝ)..t, 4 * Real.pi / 3 * (1 / H) ^ 3 := h
    _ = 4 * Real.pi / 3 * (1 / H) ^ 3 * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

lemma vol_lower (w : World) {H : ℝ} (hH : 0 < H) {r U t : ℝ} (hr : 0 ≤ r) (hU : 0 ≤ U)
    (hrU : r ≤ reach w H U) (ht : U ≤ t) :
    4 * Real.pi / 3 * r ^ 3 * (t - U) ≤ engulfVol w H t := by
  have hsplit : (∫ s in (0 : ℝ)..(t - U), dens w H t s) +
      (∫ s in (t - U)..t, dens w H t s) = engulfVol w H t :=
    intervalIntegral.integral_add_adjacent_intervals
      (dens_integrable w hH t 0 (t - U)) (dens_integrable w hH t (t - U) t)
  have h1 : (∫ _s in (0 : ℝ)..(t - U), 4 * Real.pi / 3 * r ^ 3) ≤
      ∫ s in (0 : ℝ)..(t - U), dens w H t s :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable 0 (t - U)) (dens_integrable w hH t 0 (t - U))
      (fun s hs => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr
          (hrU.trans (reach_mono w hH (by linarith [hs.2]))) 3) c_nonneg)
  have h2 : 0 ≤ ∫ s in (t - U)..t, dens w H t s :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun s _ => mul_nonneg c_nonneg (pow_nonneg (reach_nonneg w H _) 3))
  have e : (∫ _s in (0 : ℝ)..(t - U), 4 * Real.pi / 3 * r ^ 3) =
      4 * Real.pi / 3 * r ^ 3 * (t - U) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h1
  linarith

lemma exp_to_zero {g : ℝ → ℝ} {k c U : ℝ} (hk : 0 < k)
    (h : ∀ t, U ≤ t → g t ≤ c - k * t) :
    Filter.Tendsto (fun t => Real.exp (g t)) Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto g Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [Filter.eventually_ge_atTop U,
      Filter.eventually_ge_atTop ((c - b) / k)] with t h1 h2
    have h3 := h t h1
    have h4 := (div_le_iff₀ hk).1 h2
    linarith
  exact Real.tendsto_exp_atBot.comp hg

lemma exp_to_top {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ t, 0 ≤ t → k * t ≤ g t) :
    Filter.Tendsto (fun t => Real.exp (g t)) Filter.atTop Filter.atTop := by
  have hg : Filter.Tendsto g Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
      Filter.eventually_ge_atTop (b / k)] with t h1 h2
    have h3 := h t h1
    have h4 := (div_le_iff₀ hk).1 h2
    linarith
  exact Real.tendsto_exp_atTop.comp hg

lemma decay_wins (w : World) {H : ℝ} (hH : 0 < H) {a r U : ℝ} (hr : 0 ≤ r) (hU : 0 ≤ U)
    (hrU : r ≤ reach w H U) (hk : a < w.Γ * (4 * Real.pi / 3 * r ^ 3)) :
    Filter.Tendsto (fun t => Real.exp (a * t + -(w.Γ * engulfVol w H t)))
      Filter.atTop (nhds 0) := by
  obtain ⟨X, hX⟩ : ∃ X, X = w.Γ * (4 * Real.pi / 3 * r ^ 3) := ⟨_, rfl⟩
  rw [← hX] at hk
  apply exp_to_zero (k := X - a) (c := X * U) (U := U) (sub_pos.2 hk)
  intro t ht
  have h := mul_le_mul_of_nonneg_left (vol_lower w hH hr hU hrU ht) w.Γ_nonneg
  have e : w.Γ * (4 * Real.pi / 3 * r ^ 3 * (t - U)) = X * t - X * U := by
    rw [hX]
    ring
  have e2 : (X - a) * t = X * t - a * t := by ring
  rw [e] at h
  rw [e2]
  linarith

lemma expansion_wins (w : World) {H : ℝ} (hH : 0 < H) {a : ℝ}
    (hk : w.Γ * (4 * Real.pi / 3 * (1 / H) ^ 3) < a) :
    Filter.Tendsto (fun t => Real.exp (a * t + -(w.Γ * engulfVol w H t)))
      Filter.atTop Filter.atTop := by
  obtain ⟨X, hX⟩ : ∃ X, X = w.Γ * (4 * Real.pi / 3 * (1 / H) ^ 3) := ⟨_, rfl⟩
  rw [← hX] at hk
  apply exp_to_top (k := a - X) (sub_pos.2 hk)
  intro t ht
  have h := mul_le_mul_of_nonneg_left (vol_upper w hH ht) w.Γ_nonneg
  have e : w.Γ * (4 * Real.pi / 3 * (1 / H) ^ 3 * t) = X * t := by
    rw [hX]
    ring
  have e2 : (a - X) * t = a * t - X * t := by ring
  rw [e] at h
  rw [e2]
  linarith

lemma survival_eq (w : World) (H : ℝ) :
    survival w H = fun t => Real.exp (0 * t + -(w.Γ * engulfVol w H t)) := by
  funext t
  rw [zero_mul, zero_add]
  rfl

lemma falseVolume_eq (w : World) (H : ℝ) :
    falseVolume w H = fun t => Real.exp (3 * H * t + -(w.Γ * engulfVol w H t)) := by
  funext t
  rw [Real.exp_add]
  rfl

lemma rate_small (w : World) {H τ : ℝ} (hH0 : 0 < H) (hΓ : 0 < w.Γ)
    (hH : 1 / (10 : ℝ) ^ 137 ≤ H) (hΓτ : w.Γ * τ ^ 4 = 1) (hτ : (10 : ℝ) ^ 138 ≤ τ) :
    w.Γ * (4 * Real.pi / 3 * (1 / H) ^ 3) < 3 * H := by
  have h1 : (10 : ℝ) ≤ H * τ := by
    calc (10 : ℝ) = 1 / (10 : ℝ) ^ 137 * (10 : ℝ) ^ 138 := by norm_num
      _ ≤ H * τ := mul_le_mul hH hτ (by positivity) hH0.le
  have h2 : (10000 : ℝ) ≤ (H * τ) ^ 4 := by
    calc (10000 : ℝ) = 10 ^ 4 := by norm_num
      _ ≤ (H * τ) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have h3 : w.Γ * (H * τ) ^ 4 = H ^ 4 := by
    calc w.Γ * (H * τ) ^ 4 = H ^ 4 * (w.Γ * τ ^ 4) := by ring
      _ = H ^ 4 := by rw [hΓτ, mul_one]
  have h4 : w.Γ * 10000 ≤ H ^ 4 := by
    calc w.Γ * 10000 ≤ w.Γ * (H * τ) ^ 4 := mul_le_mul_of_nonneg_left h2 hΓ.le
      _ = H ^ 4 := h3
  have hC : 4 * Real.pi / 3 ≤ 6 := by linarith [Real.pi_le_four]
  have h5 : w.Γ * (4 * Real.pi / 3) ≤ w.Γ * 6 := mul_le_mul_of_nonneg_left hC hΓ.le
  have h6 : w.Γ * (4 * Real.pi / 3) < 3 * H ^ 4 := lt_of_le_of_lt h5 (by linarith)
  have e : w.Γ * (4 * Real.pi / 3 * (1 / H) ^ 3) = w.Γ * (4 * Real.pi / 3) / H ^ 3 := by
    ring
  have e2 : 3 * H * H ^ 3 = 3 * H ^ 4 := by ring
  rw [e, div_lt_iff₀ (pow_pos hH0 3), e2]
  exact h6

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, hΓ, hwall, τ, _, hΓτ, hτ, _⟩
  have hev : ∀ᶠ x in Filter.atTop, (1 / 2 : ℝ) < w.wallSpeed x :=
    hwall.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨T, hT, hv⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ x, T ≤ x → 1 / 2 ≤ w.wallSpeed x :=
    ⟨max T0 0, le_max_right _ _, fun x hx => (hT0 x ((le_max_left _ _).trans hx)).le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    have hpos : 0 < 1 / H := one_div_pos.2 hH
    have h4H : 0 < 4 * H := by linarith
    have hr : 0 < Real.exp (-(H * T)) / (4 * H) := div_pos (Real.exp_pos _) h4H
    rw [survival_eq]
    exact decay_wins w hH hr.le (by linarith : 0 ≤ T + 1 / H) (reach_lower w hH hT hv)
      (mul_pos hΓ (mul_pos c_pos (pow_pos hr 3)))
  · intro H hH
    have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
    rw [falseVolume_eq]
    exact expansion_wins w hH0 (rate_small w hH0 hΓ hH hΓτ hτ)
  · obtain ⟨K, hK⟩ : ∃ K, K = w.Γ * (4 * Real.pi / 3 * (Real.exp (-1) / 4) ^ 3) :=
      ⟨_, rfl⟩
    have hKpos : 0 < K := by
      rw [hK]
      exact mul_pos hΓ (mul_pos c_pos (pow_pos (div_pos (Real.exp_pos _) (by norm_num)) 3))
    have hT1 : 0 < T + 1 := by linarith
    refine ⟨min (1 / (T + 1)) (min 1 (K / 3)),
      lt_min (one_div_pos.2 hT1) (lt_min one_pos (by linarith)), ?_⟩
    intro H hH hlt
    have hl1 : H < 1 / (T + 1) := lt_of_lt_of_le hlt (min_le_left _ _)
    have hl2 : H < 1 :=
      lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
    have hl3 : H < K / 3 :=
      lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 1 / H := one_div_pos.2 hH
    have h4H : 0 < 4 * H := by linarith
    have hHT : H * T ≤ 1 := by
      have h := (lt_div_iff₀ hT1).1 hl1
      have e : H * (T + 1) = H * T + H := by ring
      rw [e] at h
      linarith
    have hr : 0 < Real.exp (-1) / (4 * H) := div_pos (Real.exp_pos _) h4H
    have hrU : Real.exp (-1) / (4 * H) ≤ reach w H (T + 1 / H) := by
      refine le_trans ?_ (reach_lower w hH hT hv)
      apply (div_le_div_iff_of_pos_right h4H).2
      exact Real.exp_le_exp.2 (by linarith)
    have hrate : 3 * H < w.Γ * (4 * Real.pi / 3 * (Real.exp (-1) / (4 * H)) ^ 3) := by
      have e : w.Γ * (4 * Real.pi / 3 * (Real.exp (-1) / (4 * H)) ^ 3) = K / H ^ 3 := by
        rw [hK]
        ring
      have e2 : 3 * H * H ^ 3 = 3 * H ^ 4 := by ring
      rw [e, lt_div_iff₀ (pow_pos hH 3), e2]
      have h4 : H ^ 4 ≤ H := pow_le_of_le_one hH.le hl2.le (by norm_num)
      linarith
    rw [falseVolume_eq]
    exact decay_wins w hH hr.le (by linarith : 0 ≤ T + 1 / H) hrU hrate

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ : ∃ w : World, w.Γ = 0 :=
    ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
      0, le_refl 0, fun _ => rfl,
      fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, rfl⟩
  refine ⟨w, ?_⟩
  intro hR
  have h := hR.1 1 one_pos
  have e : survival w 1 = fun _ : ℝ => (1 : ℝ) := by
    funext t
    simp [survival, hw]
  rw [e] at h
  have hc : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h hc)
