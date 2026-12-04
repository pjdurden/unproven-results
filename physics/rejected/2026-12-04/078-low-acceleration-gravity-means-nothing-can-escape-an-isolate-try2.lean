-- @@ Hyp
/-- A world of rotationally supported systems (galaxies), indexed by `ℕ`, in SI units.
`Mb i r` / `Md i r` : baryonic / dark mass enclosed within radius `r` of galaxy `i` (kg).
`v i r` : circular rotation speed at radius `r` (m/s).
`law` : the true dynamical response. It maps the Newtonian acceleration sourced by all
enclosed mass (baryons + dark matter) to the actual centripetal acceleration. It covers
modified gravity and modified inertia. Newtonian dynamics is `law = id`.
Modelling and observational inputs only:
* circular orbits obey `v²/r = law(G M_enc / r²)`;
* `flat`: every galaxy has finite total baryonic mass and an asymptotically flat rotation
  curve. This is the observed fact that dark matter or modified dynamics must explain.
Whether `law` departs from Newton, and how much dark matter there is, is left open. -/
structure World : Type where
  G : ℝ
  hG : 0 < G
  Mb : ℕ → ℝ → ℝ
  Md : ℕ → ℝ → ℝ
  v : ℕ → ℝ → ℝ
  law : ℝ → ℝ
  Mb_nonneg : ∀ i r, 0 ≤ Mb i r
  Md_nonneg : ∀ i r, 0 ≤ Md i r
  v_nonneg : ∀ i r, 0 ≤ v i r
  law_zero : law 0 = 0
  law_mono : Monotone law
  orbit : ∀ i r, 0 < r →
    (v i r) ^ 2 / r = law (G * (Mb i r + Md i r) / r ^ 2)
  flat : ∀ i, ∃ M V : ℝ, 0 < M ∧ 0 < V ∧
    Filter.Tendsto (Mb i) Filter.atTop (nhds M) ∧
    Filter.Tendsto (v i) Filter.atTop (nhds V)

/-- MOND hypothesis (Milgrom 1983). There is an acceleration scale `a₀ ≈ 1.2e-10 m/s²`
(taken to lie in `[1.0e-10, 1.5e-10]`) such that:
* dynamics is never weaker than Newton's (`law x ≥ x`). The departure is a boost;
* Newton holds well above `a₀`: `law x / x → 1` as `x → ∞`;
* well below `a₀` the response is the deep-MOND law `law x ~ √(a₀ x)` as `x → 0⁺`.
  Because `√(a₀ x) > x` exactly when `x < a₀`, `a₀` is the transition scale. This limit
  also fixes `a₀` uniquely, so the numerical window is a real constraint;
* there is little or no dark matter: in every galaxy, at every radius, dark mass is at
  most 10% of baryonic mass. Through `orbit` and `flat`, the observed flat rotation curves
  must then come from visible matter plus the modified law. -/
def Hypothesis (w : World) : Prop :=
  ∃ a₀ : ℝ, (1.0e-10 : ℝ) ≤ a₀ ∧ a₀ ≤ (1.5e-10 : ℝ) ∧
    (∀ x : ℝ, 0 < x → x ≤ w.law x) ∧
    Filter.Tendsto (fun x => w.law x / x) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    (∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)

def a0w : ℝ := 1.2e-10
def Gw : ℝ := 6.674e-11

theorem a0w_pos : 0 < a0w := by norm_num [a0w]
theorem Gw_pos : 0 < Gw := by norm_num [Gw]

theorem orbitSat (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw / r + Real.sqrt (a0w * Gw)) ^ 2 / r
      = Gw * (1 + 0) / r ^ 2 + Real.sqrt (a0w * (Gw * (1 + 0) / r ^ 2)) := by
  have e : a0w * (Gw * (1 + 0) / r ^ 2) = (a0w * Gw) / r ^ 2 := by ring
  rw [e, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le,
    Real.sq_sqrt (add_nonneg (div_nonneg Gw_pos.le hr.le) (Real.sqrt_nonneg _))]
  ring

theorem flatSat : Filter.Tendsto (fun r : ℝ => Real.sqrt (Gw / r + Real.sqrt (a0w * Gw)))
    Filter.atTop (nhds (Real.sqrt (Real.sqrt (a0w * Gw)))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const (Real.sqrt (a0w * Gw)))
  rw [zero_add] at h2
  exact h2

theorem limInfSat : Filter.Tendsto (fun x : ℝ => (x + Real.sqrt (a0w * x)) / x)
    Filter.atTop (nhds 1) := by
  have key : ∀ x : ℝ, 0 < x →
      1 + Real.sqrt (a0w / x) = (x + Real.sqrt (a0w * x)) / x := by
    intro x hx
    rw [← mul_div_mul_right a0w x hx.ne', Real.sqrt_div' _ (mul_self_nonneg x),
      Real.sqrt_mul_self hx.le, add_div, div_self hx.ne']
  have h1 : Filter.Tendsto (fun x : ℝ => a0w / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_add 1
  rw [Real.sqrt_zero, add_zero] at h2
  exact h2.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono key)

theorem limZeroSat : Filter.Tendsto
    (fun x : ℝ => (x + Real.sqrt (a0w * x)) / Real.sqrt (a0w * x))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have ha := a0w_pos
  have hA : 0 < Real.sqrt a0w := Real.sqrt_pos.mpr ha
  have hA' : Real.sqrt a0w ≠ 0 := hA.ne'
  have key : ∀ x : ℝ, x ∈ Set.Ioi (0 : ℝ) →
      1 + Real.sqrt x / Real.sqrt a0w
        = (x + Real.sqrt (a0w * x)) / Real.sqrt (a0w * x) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have hS : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx'
    have hxx : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx'.le).symm
    have h3 : Real.sqrt x / Real.sqrt a0w * Real.sqrt a0w = Real.sqrt x := by
      field_simp
    rw [Real.sqrt_mul ha.le x, eq_div_iff (mul_pos hA hS).ne']
    linear_combination Real.sqrt x * h3 - hxx
  have h1 : Filter.Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := (h1.div_const (Real.sqrt a0w)).const_add 1
  rw [Real.sqrt_zero, zero_div, add_zero] at h2
  exact h2.congr' (eventually_mem_nhdsWithin.mono key)

/-- MOND-like world: law `x + √(a₀ x)`, purely baryonic galaxies with flat curves. -/
def wSat : World where
  G := Gw
  hG := Gw_pos
  Mb := fun _ _ => 1
  Md := fun _ _ => 0
  v := fun _ r => Real.sqrt (Gw / r + Real.sqrt (a0w * Gw))
  law := fun x => x + Real.sqrt (a0w * x)
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun _ _ => le_refl 0
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := by simp
  law_mono := by
    intro a b hab
    show a + Real.sqrt (a0w * a) ≤ b + Real.sqrt (a0w * b)
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab a0w_pos.le)
    linarith
  orbit := fun _ r hr => orbitSat r hr
  flat := fun _ => ⟨1, Real.sqrt (Real.sqrt (a0w * Gw)), one_pos,
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos a0w_pos Gw_pos)),
    tendsto_const_nhds, flatSat⟩

theorem orbitNewt (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw / r + Gw) ^ 2 / r = Gw * (1 + max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  rw [Real.sq_sqrt (add_nonneg (div_nonneg Gw_pos.le hr.le) Gw_pos.le), max_eq_left hr.le]
  field_simp <;> ring

theorem flatNewt : Filter.Tendsto (fun r : ℝ => Real.sqrt (Gw / r + Gw))
    Filter.atTop (nhds (Real.sqrt Gw)) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const Gw)
  rw [zero_add] at h2
  exact h2

/-- Newtonian world: flat rotation curves come from a growing dark halo. -/
def wNewt : World where
  G := Gw
  hG := Gw_pos
  Mb := fun _ _ => 1
  Md := fun _ r => max r 0
  v := fun _ r => Real.sqrt (Gw / r + Gw)
  law := id
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun _ r => le_max_right r 0
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun _ r hr => orbitNewt r hr
  flat := fun _ => ⟨1, Real.sqrt Gw, one_pos, Real.sqrt_pos.mpr Gw_pos,
    tendsto_const_nhds, flatNewt⟩

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨wSat, ?_⟩
  unfold Hypothesis
  refine ⟨a0w, by norm_num [a0w], by norm_num [a0w], ?_, limInfSat, limZeroSat, ?_⟩
  · intro x _
    show x ≤ x + Real.sqrt (a0w * x)
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · intro i r _
    show (0 : ℝ) ≤ 1 / 10
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨wNewt, ?_⟩
  intro h
  unfold Hypothesis at h
  obtain ⟨a, _, _, _, _, _, hDM⟩ := h
  have h1 := hDM 0 1 one_pos
  change max (1 : ℝ) 0 ≤ 1 / 10 at h1
  rw [max_eq_left zero_le_one] at h1
  norm_num at h1

-- @@ Stmt
/-- Unbounded potential well: for every point mass `M > 0` and every starting radius
`r > 0`, the work per unit mass needed to climb from `r` to `R` against the true
dynamical response, `∫_r^R law(G M / s²) ds`, grows without bound as `R → ∞`.
Escape to infinity is impossible from any isolated mass. -/
def Result (w : World) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ r : ℝ, 0 < r →
    Filter.Tendsto (fun R : ℝ => ∫ s in r..R, w.law (w.G * M / s ^ 2))
      Filter.atTop Filter.atTop

-- @@ Proof
lemma integrand_antitoneOn (w : World) {M : ℝ} (hM : 0 < M) :
    AntitoneOn (fun s : ℝ => w.law (w.G * M / s ^ 2)) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) < a := ha
  have hGM : 0 ≤ w.G * M := (mul_pos w.hG hM).le
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h1 : 1 / b ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha' 2) hsq
  show w.law (w.G * M / b ^ 2) ≤ w.law (w.G * M / a ^ 2)
  apply w.law_mono
  calc w.G * M / b ^ 2 = w.G * M * (1 / b ^ 2) := by ring
    _ ≤ w.G * M * (1 / a ^ 2) := mul_le_mul_of_nonneg_left h1 hGM
    _ = w.G * M / a ^ 2 := by ring

lemma integrand_intervalIntegrable (w : World) {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => w.law (w.G * M / s ^ 2)) MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply (integrand_antitoneOn w hM).mono
  intro x hx
  rcases Set.mem_uIcc.mp hx with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

lemma inv_intervalIntegrable' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ => c * s⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.mul
  apply continuousOn_inv₀.mono
  intro x hx
  rcases Set.mem_uIcc.mp hx with h | h
  · exact (lt_of_lt_of_le ha h.1).ne'
  · exact (lt_of_lt_of_le hb h.1).ne'

lemma sq_tendsto_atTop : Filter.Tendsto (fun s : ℝ => s ^ 2) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
  show s ≤ s ^ 2
  nlinarith

lemma eventual_lower (w : World) {a₀ : ℝ} (ha : 0 < a₀)
    (hdeep : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ S : ℝ, 0 < S ∧
      ∀ s : ℝ, S ≤ s → c * s⁻¹ ≤ w.law (w.G * M / s ^ 2) := by
  have hK : 0 < w.G * M := mul_pos w.hG hM
  have hg0 : Filter.Tendsto (fun s : ℝ => w.G * M / s ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop sq_tendsto_atTop
  have hg : Filter.Tendsto (fun s : ℝ => w.G * M / s ^ 2) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hg0, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_pos hK (pow_pos hs 2)
  have h := hdeep.comp hg
  have hev := h (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hev
  refine ⟨Real.sqrt (a₀ * (w.G * M)) / 2, half_pos (Real.sqrt_pos.mpr (mul_pos ha hK)),
    max N 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro s hs
  have hs1 : 0 < s := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs)
  have hq : (1 / 2 : ℝ) < w.law (w.G * M / s ^ 2) / Real.sqrt (a₀ * (w.G * M / s ^ 2)) :=
    hN s (le_trans (le_max_left _ _) hs)
  have e : a₀ * (w.G * M / s ^ 2) = (a₀ * (w.G * M)) / s ^ 2 := by ring
  rw [e, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs1.le] at hq
  set L := w.law (w.G * M / s ^ 2) with hLdef
  set A := Real.sqrt (a₀ * (w.G * M)) with hAdef
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos ha hK)
  have hA' : A ≠ 0 := hA.ne'
  have hs' : s ≠ 0 := hs1.ne'
  have hd : 0 < A / s := div_pos hA hs1
  have hL : L / (A / s) * (A / s) = L := by field_simp
  have key : A / s / 2 ≤ L := by
    have h1 : 0 < (L / (A / s) - 1 / 2) * (A / s) := mul_pos (sub_pos.mpr hq) hd
    have h2 : (L / (A / s) - 1 / 2) * (A / s) = L - A / s / 2 := by
      rw [sub_mul, hL]; ring
    linarith
  calc A / 2 * s⁻¹ = A / s / 2 := by ring
    _ ≤ L := key

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH M hM r hr
  obtain ⟨a₀, ha1, _, _, _, hdeep, _⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  obtain ⟨c, hc, S₀, _, hlow⟩ := eventual_lower w ha hdeep hM
  have hS : 0 < max S₀ r := lt_of_lt_of_le hr (le_max_right _ _)
  have hrS : r ≤ max S₀ r := le_max_right _ _
  have hS₀S : S₀ ≤ max S₀ r := le_max_left _ _
  have hlim : Filter.Tendsto (fun R : ℝ => c * Real.log (R / max S₀ r))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const hS)).const_mul_atTop hc
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (max S₀ r)] with R hR
  have hRpos : 0 < R := lt_of_lt_of_le hS hR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (integrand_intervalIntegrable w hM hr hS) (integrand_intervalIntegrable w hM hS hRpos)
  have hnn : 0 ≤ ∫ s in r..max S₀ r, w.law (w.G * M / s ^ 2) := by
    apply intervalIntegral.integral_nonneg hrS
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hr hu.1
    have h0' : (0 : ℝ) ≤ w.G * M / u ^ 2 := (div_pos (mul_pos w.hG hM) (pow_pos hu0 2)).le
    have h0 := w.law_mono h0'
    rw [w.law_zero] at h0
    exact h0
  have hcmp : ∫ s in max S₀ r..R, c * s⁻¹
      ≤ ∫ s in max S₀ r..R, w.law (w.G * M / s ^ 2) := by
    apply intervalIntegral.integral_mono_on hR
    · exact inv_intervalIntegrable' hS hRpos c
    · exact integrand_intervalIntegrable w hM hS hRpos
    · intro x hx
      exact hlow x (le_trans hS₀S hx.1)
  have hval : ∫ s in max S₀ r..R, c * s⁻¹ = c * Real.log (R / max S₀ r) := by
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos hS hRpos]
  show c * Real.log (R / max S₀ r) ≤ ∫ s in r..R, w.law (w.G * M / s ^ 2)
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  have h1 := h 1 one_pos 1 one_pos
  have hbound : ∀ R : ℝ, 1 ≤ R →
      ∫ s in (1 : ℝ)..R, wNewt.law (wNewt.G * 1 / s ^ 2) ≤ Gw := by
    intro R hR
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun y : ℝ => -Gw * y⁻¹) (wNewt.law (wNewt.G * 1 / x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos hx.1).ne'
      have hd := (hasDerivAt_inv hx0).const_mul (-Gw)
      convert hd using 1
      show Gw * 1 / x ^ 2 = -Gw * -(x ^ 2)⁻¹
      ring
    have hint : IntervalIntegrable (fun x : ℝ => wNewt.law (wNewt.G * 1 / x ^ 2))
        MeasureTheory.volume 1 R :=
      integrand_intervalIntegrable wNewt one_pos one_pos (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hRpos : 0 < R := by linarith
    have hpos : 0 < Gw * R⁻¹ := mul_pos Gw_pos (inv_pos.mpr hRpos)
    show -Gw * R⁻¹ - -Gw * (1 : ℝ)⁻¹ ≤ Gw
    rw [inv_one]
    linarith
  have hev := h1.eventually (Filter.eventually_gt_atTop Gw)
  obtain ⟨R, hR1, hR2⟩ := (hev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have h3 : Gw < ∫ s in (1 : ℝ)..R, wNewt.law (wNewt.G * 1 / s ^ 2) := hR1
  have h4 := hbound R hR2
  linarith
