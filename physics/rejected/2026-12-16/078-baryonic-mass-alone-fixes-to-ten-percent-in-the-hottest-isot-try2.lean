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
/-- `ρ` is the density of a thin isothermal gas with one-dimensional thermal speed `σ`
(`σ² = k T / m`, pressure `σ² ρ`) in hydrostatic equilibrium in the true gravity of
galaxy `i`, whose acceleration at radius `r` is `v² / r`. The gas self-gravity is neglected. -/
def Atmosphere (w : World) (i : ℕ) (σ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    0 < ρ r ∧ HasDerivAt ρ (-(ρ r * ((w.v i r) ^ 2 / r) / σ ^ 2)) r

/-- The gas outside radius `R` has finite mass (the constant factor `4π` is dropped). -/
def FiniteOutside (ρ : ℝ → ℝ) (R : ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Ioi R)

/-- One universal constant `A` fixes, from the total baryonic mass `M` alone, the
temperature above which no galaxy can hold an isothermal atmosphere of finite mass. -/
def Result (w : World) : Prop :=
  ∃ A : ℝ, w.G * (1.0e-10 : ℝ) / 9 ≤ A ∧ A ≤ w.G * (1.5e-10 : ℝ) / 9 ∧
    ∀ (i : ℕ) (M : ℝ), Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ → ℝ, Atmosphere w i σ ρ →
        (σ ^ 4 < A * M → ∀ R : ℝ, 0 < R → FiniteOutside ρ R) ∧
        (11 / 10 * (A * M) < σ ^ 4 → ∀ R : ℝ, 0 < R → ¬ FiniteOutside ρ R)

-- @@ Proof
theorem key_alg (a B X r u L : ℝ) (hs : 0 < a * X) (hr : 0 < r)
    (hX : X * r ^ 2 = B) (hL : u ^ 2 / r = L) :
    u ^ 4 = (L / Real.sqrt (a * X)) ^ 2 * (a * B) := by
  have hu : u ^ 2 = L * r := (div_eq_iff hr.ne').mp hL
  have h1 : (L / Real.sqrt (a * X)) ^ 2 = L ^ 2 / (a * X) := by
    rw [div_pow, Real.sq_sqrt hs.le]
  rw [h1, div_mul_eq_mul_div, eq_div_iff hs.ne', ← hX]
  linear_combination (a * X * (u ^ 2 + L * r)) * hu

theorem speed_band (w : World) (h : Hypothesis w) :
    ∃ a : ℝ, (1.0e-10 : ℝ) ≤ a ∧ a ≤ (1.5e-10 : ℝ) ∧
      ∀ (i : ℕ) (M : ℝ), Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
        ∃ V : ℝ, Filter.Tendsto (w.v i) Filter.atTop (nhds V) ∧
          a * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a * (w.G * M)) := by
  unfold Hypothesis at h
  obtain ⟨a, ha1, ha2, _, _, hdeep, hDM⟩ := h
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  refine ⟨a, ha1, ha2, ?_⟩
  intro i M hM
  obtain ⟨M', V, hMpos, _, hM', hv⟩ := w.flat i
  have hMM : M' = M := tendsto_nhds_unique hM' hM
  rw [hMM] at hMpos
  refine ⟨V, hv, ?_⟩
  have hG := w.hG
  have evM : ∀ᶠ r in Filter.atTop, 0 < w.Mb i r := (tendsto_order.1 hM).1 0 hMpos
  have ev0 : ∀ᶠ r : ℝ in Filter.atTop, 0 < r := Filter.eventually_gt_atTop (0 : ℝ)
  have hnum : Filter.Tendsto (fun r => w.G * (11 / 10 * w.Mb i r)) Filter.atTop
      (nhds (w.G * (11 / 10 * M))) := (hM.const_mul (11 / 10)).const_mul w.G
  have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop two_ne_zero
  have hup : Filter.Tendsto (fun r => w.G * (11 / 10 * w.Mb i r) / r ^ 2) Filter.atTop
      (nhds 0) := hnum.div_atTop hsq
  have hx0 : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [ev0] with r hr
        exact div_nonneg (mul_nonneg hG.le
          (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))) (sq_nonneg r)
      · filter_upwards [ev0] with r hr
        have hd := hDM i r hr
        have h1 : w.G * (w.Mb i r + w.Md i r) ≤ w.G * (11 / 10 * w.Mb i r) :=
          mul_le_mul_of_nonneg_left (by linarith) hG.le
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (sq_nonneg r))
        calc w.G * (w.Mb i r + w.Md i r) / r ^ 2
            = w.G * (w.Mb i r + w.Md i r) * (r ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ w.G * (11 / 10 * w.Mb i r) * (r ^ 2)⁻¹ := h2
          _ = w.G * (11 / 10 * w.Mb i r) / r ^ 2 := (div_eq_mul_inv _ _).symm
    · filter_upwards [ev0, evM] with r hr hm
      have hd := w.Md_nonneg i r
      have hs : 0 < w.Mb i r + w.Md i r := by linarith
      exact div_pos (mul_pos hG hs) (pow_pos hr 2)
  obtain ⟨Q, hQ, hQe⟩ : ∃ Q : ℝ → ℝ, Filter.Tendsto Q Filter.atTop (nhds 1) ∧
      ∀ᶠ r in Filter.atTop, 0 ≤ Q r ∧
        (w.v i r) ^ 4 = Q r * (a * (w.G * (w.Mb i r + w.Md i r))) := by
    refine ⟨fun r => (w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
      Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))) ^ 2, ?_, ?_⟩
    · have h1 := (hdeep.comp hx0).pow 2
      rw [one_pow] at h1
      exact h1
    · filter_upwards [ev0, evM] with r hr hm
      have hd := w.Md_nonneg i r
      have hs : 0 < w.Mb i r + w.Md i r := by linarith
      have hx : 0 < w.G * (w.Mb i r + w.Md i r) / r ^ 2 :=
        div_pos (mul_pos hG hs) (pow_pos hr 2)
      have hr' : r ≠ 0 := hr.ne'
      have hX : w.G * (w.Mb i r + w.Md i r) / r ^ 2 * r ^ 2
          = w.G * (w.Mb i r + w.Md i r) := by
        field_simp
      exact ⟨sq_nonneg _, key_alg a _ _ r _ _ (mul_pos ha hx) hr hX (w.orbit i r hr)⟩
  have hv4 : Filter.Tendsto (fun r => (w.v i r) ^ 4) Filter.atTop (nhds (V ^ 4)) := hv.pow 4
  have hB : Filter.Tendsto (fun r => Q r * (a * (w.G * w.Mb i r))) Filter.atTop
      (nhds (1 * (a * (w.G * M)))) := hQ.mul ((hM.const_mul w.G).const_mul a)
  have hB' : Filter.Tendsto (fun r => 11 / 10 * (Q r * (a * (w.G * w.Mb i r)))) Filter.atTop
      (nhds (11 / 10 * (1 * (a * (w.G * M))))) := hB.const_mul (11 / 10)
  have e1 : ∀ᶠ r in Filter.atTop, Q r * (a * (w.G * w.Mb i r)) ≤ (w.v i r) ^ 4 := by
    filter_upwards [hQe] with r hr
    rw [hr.2]
    have hd := w.Md_nonneg i r
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hG.le) ha.le) hr.1
  have e2 : ∀ᶠ r in Filter.atTop,
      (w.v i r) ^ 4 ≤ 11 / 10 * (Q r * (a * (w.G * w.Mb i r))) := by
    filter_upwards [hQe, ev0] with r hr hr0
    rw [hr.2]
    have hd := hDM i r hr0
    have h1 : w.Mb i r + w.Md i r ≤ 11 / 10 * w.Mb i r := by linarith
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hG.le) ha.le) hr.1
    have h3 : Q r * (a * (w.G * (11 / 10 * w.Mb i r)))
        = 11 / 10 * (Q r * (a * (w.G * w.Mb i r))) := by ring
    rw [h3] at h2
    exact h2
  have l1 := le_of_tendsto_of_tendsto hB hv4 e1
  have l2 := le_of_tendsto_of_tendsto hv4 hB' e2
  rw [one_mul] at l1 l2
  exact ⟨l1, l2⟩

theorem deriv_weight (w : World) (i : ℕ) (σ : ℝ) (ρ : ℝ → ℝ) (hA : Atmosphere w i σ ρ)
    (p r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ρ x * x ^ p)
      ((ρ r * r ^ p / r) * (p - (w.v i r) ^ 2 / σ ^ 2)) r := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ p) (p * r ^ (p - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h : HasDerivAt (fun x : ℝ => ρ x * x ^ p)
      (-(ρ r * ((w.v i r) ^ 2 / r) / σ ^ 2) * r ^ p + ρ r * (p * r ^ (p - 1))) r :=
    (hA r hr).2.mul h2
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne']
  ring

theorem contGas (w : World) (i : ℕ) (σ : ℝ) (ρ : ℝ → ℝ) (hA : Atmosphere w i σ ρ) :
    ContinuousOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Ioi 0) := by
  intro x hx
  have h1 : ContinuousAt (fun r : ℝ => r ^ 2) x := (continuous_pow 2).continuousAt
  have h2 : ContinuousAt ρ x := (hA x hx).2.continuousAt
  have h3 : ContinuousAt (fun r : ℝ => r ^ 2 * ρ r) x := h1.mul h2
  exact h3.continuousWithinAt

theorem split_alg (a b P : ℝ) (hP : 0 < P) : a * b = (b * P) * (a / P) := by
  have hP' : P ≠ 0 := hP.ne'
  field_simp

theorem finite_of (w : World) (i : ℕ) (σ V : ℝ) (ρ : ℝ → ℝ) (hσ : 0 < σ)
    (hA : Atmosphere w i σ ρ) (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V))
    (h : 3 * σ ^ 2 < V ^ 2) (R : ℝ) (hR : 0 < R) : FiniteOutside ρ R := by
  have hs : 0 < σ ^ 2 := pow_pos hσ 2
  obtain ⟨p, hp3, hp⟩ := exists_between ((lt_div_iff₀ hs).mpr h)
  have hp' : p * σ ^ 2 < V ^ 2 := (lt_div_iff₀ hs).mp hp
  have hv2 : Filter.Tendsto (fun r => (w.v i r) ^ 2) Filter.atTop (nhds (V ^ 2)) := hv.pow 2
  have ev : ∀ᶠ r in Filter.atTop, p * σ ^ 2 < (w.v i r) ^ 2 := (tendsto_order.1 hv2).1 _ hp'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
  obtain ⟨R1, hN1, hR1⟩ : ∃ R1 : ℝ, N ≤ R1 ∧ R ≤ R1 :=
    ⟨max N R, le_max_left N R, le_max_right N R⟩
  have hpos : 0 < R1 := lt_of_lt_of_le hR hR1
  have hder : ∀ r : ℝ, R1 ≤ r → HasDerivAt (fun x : ℝ => ρ x * x ^ p)
      ((ρ r * r ^ p / r) * (p - (w.v i r) ^ 2 / σ ^ 2)) r :=
    fun r hr => deriv_weight w i σ ρ hA p r (lt_of_lt_of_le hpos hr)
  have anti : AntitoneOn (fun x : ℝ => ρ x * x ^ p) (Set.Ici R1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R1)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : R1 ≤ x := interior_subset hx
    have hxp : 0 < x := lt_of_lt_of_le hpos hx'
    rw [(hder x hx').deriv]
    have h1 : 0 ≤ ρ x * x ^ p / x :=
      div_nonneg (mul_nonneg (hA x hxp).1.le (Real.rpow_nonneg hxp.le p)) hxp.le
    have h2 : p ≤ (w.v i x) ^ 2 / σ ^ 2 :=
      (le_div_iff₀ hs).mpr (hN x (le_trans hN1 hx')).le
    exact mul_nonpos_iff.mpr (Or.inl ⟨h1, by linarith⟩)
  have hcont := contGas w i σ ρ hA
  have tail : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Ioi R1) := by
    have hg0 : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (2 - p)) (Set.Ioi R1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hpos
    have hg : MeasureTheory.Integrable (fun r : ℝ => (ρ R1 * R1 ^ p) * r ^ (2 - p))
        (MeasureTheory.volume.restrict (Set.Ioi R1)) :=
      MeasureTheory.Integrable.const_mul hg0 (ρ R1 * R1 ^ p)
    refine MeasureTheory.Integrable.mono' hg ?_ ?_
    · exact (hcont.mono (fun x hx => lt_trans hpos (Set.mem_Ioi.mp hx))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : R1 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := lt_trans hpos hr1
      have hP : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
      have hb : ρ r * r ^ p ≤ ρ R1 * R1 ^ p :=
        anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr1.le) hr1.le
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (hA r hr0).1.le),
        Real.rpow_sub hr0, Real.rpow_two, split_alg (r ^ 2) (ρ r) (r ^ p) hP]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg (sq_nonneg r) hP.le)
  have hsub : Set.Icc R R1 ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    have hx1 : R ≤ x := (Set.mem_Icc.mp hx).1
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hR hx1)
  have hcontI : ContinuousOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Icc R R1) := hcont.mono hsub
  have head : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Icc R R1) :=
    hcontI.integrableOn_Icc
  unfold FiniteOutside
  refine (head.union tail).mono_set ?_
  intro x hx
  rcases lt_or_ge R1 x with h1 | h1
  · exact Or.inr h1
  · exact Or.inl ⟨(Set.mem_Ioi.mp hx).le, h1⟩

theorem inv_bound (c r y : ℝ) (hc : 0 < c) (hr : 0 < r) (h : c ≤ y * r ^ 3) :
    r⁻¹ ≤ c⁻¹ * (r ^ 2 * y) := by
  have e : r * (r ^ 2 * y) = y * r ^ 3 := by ring
  rw [inv_mul_eq_div, le_div_iff₀ hc, inv_mul_le_iff₀ hr, e]
  exact h

theorem infinite_of (w : World) (i : ℕ) (σ V : ℝ) (ρ : ℝ → ℝ) (hσ : 0 < σ)
    (hA : Atmosphere w i σ ρ) (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V))
    (h : V ^ 2 < 3 * σ ^ 2) (R : ℝ) (hR : 0 < R) : ¬ FiniteOutside ρ R := by
  intro hint
  unfold FiniteOutside at hint
  have hs : 0 < σ ^ 2 := pow_pos hσ 2
  have hv2 : Filter.Tendsto (fun r => (w.v i r) ^ 2) Filter.atTop (nhds (V ^ 2)) := hv.pow 2
  have ev : ∀ᶠ r in Filter.atTop, (w.v i r) ^ 2 < 3 * σ ^ 2 := (tendsto_order.1 hv2).2 _ h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
  obtain ⟨R1, hN1, hR1⟩ : ∃ R1 : ℝ, N ≤ R1 ∧ R ≤ R1 :=
    ⟨max N R, le_max_left N R, le_max_right N R⟩
  have hpos : 0 < R1 := lt_of_lt_of_le hR hR1
  have hder : ∀ r : ℝ, R1 ≤ r → HasDerivAt (fun x : ℝ => ρ x * x ^ (3 : ℝ))
      ((ρ r * r ^ (3 : ℝ) / r) * (3 - (w.v i r) ^ 2 / σ ^ 2)) r :=
    fun r hr => deriv_weight w i σ ρ hA 3 r (lt_of_lt_of_le hpos hr)
  have mono : MonotoneOn (fun x : ℝ => ρ x * x ^ (3 : ℝ)) (Set.Ici R1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R1)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : R1 ≤ x := interior_subset hx
    have hxp : 0 < x := lt_of_lt_of_le hpos hx'
    rw [(hder x hx').deriv]
    have h1 : 0 ≤ ρ x * x ^ (3 : ℝ) / x :=
      div_nonneg (mul_nonneg (hA x hxp).1.le (Real.rpow_nonneg hxp.le 3)) hxp.le
    have h2 : (w.v i x) ^ 2 / σ ^ 2 ≤ 3 :=
      (div_le_iff₀ hs).mpr (hN x (le_trans hN1 hx')).le
    exact mul_nonneg h1 (by linarith)
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, R1 ≤ r → c ≤ ρ r * r ^ 3 := by
    refine ⟨ρ R1 * R1 ^ (3 : ℝ),
      mul_pos (hA R1 hpos).1 (Real.rpow_pos_of_pos hpos 3), ?_⟩
    intro r hr
    have h1 : ρ R1 * R1 ^ (3 : ℝ) ≤ ρ r * r ^ (3 : ℝ) :=
      mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
    have h2 : r ^ (3 : ℝ) = r ^ 3 := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact h1
  have h1 : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Ioi R1) :=
    hint.mono_set (Set.Ioi_subset_Ioi hR1)
  have h2 : MeasureTheory.Integrable (fun r : ℝ => c⁻¹ * (r ^ 2 * ρ r))
      (MeasureTheory.volume.restrict (Set.Ioi R1)) :=
    MeasureTheory.Integrable.const_mul h1 c⁻¹
  have h3 : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioi R1) := by
    refine MeasureTheory.Integrable.mono' h2 ?_ ?_
    · have hm : Measurable (fun r : ℝ => r ^ (-1 : ℝ)) := measurable_id.pow_const (-1 : ℝ)
      exact hm.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : R1 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := lt_trans hpos hr1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.rpow_neg_one]
      exact inv_bound c r (ρ r) hc hr0 (hcb r hr1.le)
  exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff hpos).mp h3)

/-- Atmospheres exist at every temperature when the rotation curve is continuous. -/
theorem exists_atm (w : World) (i : ℕ) (σ : ℝ)
    (hv : ContinuousOn (w.v i) (Set.Ioi 0)) : ∃ ρ : ℝ → ℝ, Atmosphere w i σ ρ := by
  have hg : ContinuousOn (fun s : ℝ => (w.v i s) ^ 2 / s) (Set.Ioi 0) :=
    (hv.pow 2).div continuousOn_id (fun s hs => (Set.mem_Ioi.mp hs).ne')
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ r : ℝ, 0 < r → HasDerivAt F ((w.v i r) ^ 2 / r) r := by
    refine ⟨fun u => ∫ s in (1 : ℝ)..u, (w.v i s) ^ 2 / s, ?_⟩
    intro r hr
    have hsub : Set.uIcc 1 r ⊆ Set.Ioi (0 : ℝ) := by
      intro s hs
      show (0 : ℝ) < s
      rcases Set.mem_uIcc.mp hs with h | h
      · linarith [h.1]
      · linarith [h.1]
    have hi : IntervalIntegrable (fun s : ℝ => (w.v i s) ^ 2 / s)
        MeasureTheory.volume 1 r := (hg.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hi
      (hg.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hg.continuousAt (Ioi_mem_nhds hr))
  refine ⟨fun r => Real.exp (F r * (-(σ ^ 2)⁻¹)), ?_⟩
  intro r hr
  refine ⟨Real.exp_pos _, ?_⟩
  have h1 : HasDerivAt (fun u => F u * (-(σ ^ 2)⁻¹))
      ((w.v i r) ^ 2 / r * (-(σ ^ 2)⁻¹)) r := (hF r hr).mul_const _
  have h2 : HasDerivAt (fun u => Real.exp (F u * (-(σ ^ 2)⁻¹)))
      (Real.exp (F r * (-(σ ^ 2)⁻¹)) * ((w.v i r) ^ 2 / r * (-(σ ^ 2)⁻¹))) r := h1.exp
  have e : Real.exp (F r * (-(σ ^ 2)⁻¹)) * ((w.v i r) ^ 2 / r * (-(σ ^ 2)⁻¹))
      = -(Real.exp (F r * (-(σ ^ 2)⁻¹)) * ((w.v i r) ^ 2 / r) / σ ^ 2) := by
    rw [div_eq_mul_inv _ (σ ^ 2)]
    ring
  exact h2.congr_deriv e

theorem window_aux (G a b : ℝ) (hG : 0 ≤ G) (h : a ≤ b) : G * a / 9 ≤ G * b / 9 := by
  have h1 := mul_le_mul_of_nonneg_left h hG
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨a, ha1, ha2, hb⟩ := speed_band w hw
  unfold Result
  refine ⟨w.G * a / 9, window_aux _ _ _ w.hG.le ha1, window_aux _ _ _ w.hG.le ha2, ?_⟩
  intro i M hM σ hσ ρ hρ
  obtain ⟨V, hv, hlo, hhi⟩ := hb i M hM
  constructor
  · intro hlt R hR
    refine finite_of w i σ V ρ hσ hρ hv ?_ R hR
    by_contra hcon
    have h1 : V ^ 2 ≤ 3 * σ ^ 2 := not_lt.mp hcon
    have h2 := mul_self_le_mul_self (sq_nonneg V) h1
    nlinarith [h2, hlt, hlo]
  · intro hlt R hR
    refine infinite_of w i σ V ρ hσ hρ hv ?_ R hR
    by_contra hcon
    have h1 : 3 * σ ^ 2 ≤ V ^ 2 := not_lt.mp hcon
    have h0 : 0 ≤ 3 * σ ^ 2 := by positivity
    have h2 := mul_self_le_mul_self h0 h1
    nlinarith [h2, hlt, hhi]

theorem orbitHalo (c : ℝ) (hc : 0 ≤ c) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw / r + Gw * c) ^ 2 / r = Gw * (1 + c * max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  rw [Real.sq_sqrt (add_nonneg (div_nonneg Gw_pos.le hr.le) (mul_nonneg Gw_pos.le hc)),
    max_eq_left hr.le]
  field_simp

theorem flatHalo (c : ℝ) : Filter.Tendsto (fun r : ℝ => Real.sqrt (Gw / r + Gw * c))
    Filter.atTop (nhds (Real.sqrt (Gw * c))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const (Gw * c))
  rw [zero_add] at h2
  exact h2

theorem cpos (i : ℕ) : (0 : ℝ) < (i : ℝ) + 1 := by positivity

/-- Newtonian world: equal baryonic masses, dark halos of different strength. -/
def wHalo : World where
  G := Gw
  hG := Gw_pos
  Mb := fun _ _ => 1
  Md := fun i r => ((i : ℝ) + 1) * max r 0
  v := fun i r => Real.sqrt (Gw / r + Gw * ((i : ℝ) + 1))
  law := id
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun i r => mul_nonneg (cpos i).le (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitHalo ((i : ℝ) + 1) (cpos i).le r hr
  flat := fun i => ⟨1, Real.sqrt (Gw * ((i : ℝ) + 1)), one_pos,
    Real.sqrt_pos.mpr (mul_pos Gw_pos (cpos i)), tendsto_const_nhds, flatHalo _⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wHalo, ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨A, _, _, h⟩ := hR
  have hg := Gw_pos
  have hc : ∀ i : ℕ, ContinuousOn (wHalo.v i) (Set.Ioi 0) := by
    intro i
    have h1 : ContinuousOn (fun r : ℝ => Gw / r) (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun r hr => (Set.mem_Ioi.mp hr).ne')
    have h2 : ContinuousOn (fun r : ℝ => Gw / r + Gw * ((i : ℝ) + 1)) (Set.Ioi 0) :=
      h1.add continuousOn_const
    have h3 : ContinuousOn (fun r : ℝ => Real.sqrt (Gw / r + Gw * ((i : ℝ) + 1)))
        (Set.Ioi 0) := Real.continuous_sqrt.comp_continuousOn h2
    exact h3
  have hM : ∀ i : ℕ, Filter.Tendsto (wHalo.Mb i) Filter.atTop (nhds 1) := by
    intro i
    show Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1)
    exact tendsto_const_nhds
  have hV : ∀ i : ℕ, Filter.Tendsto (wHalo.v i) Filter.atTop
      (nhds (Real.sqrt (Gw * ((i : ℝ) + 1)))) := fun i => flatHalo ((i : ℝ) + 1)
  have hV2 : ∀ i : ℕ, Real.sqrt (Gw * ((i : ℝ) + 1)) ^ 2 = Gw * ((i : ℝ) + 1) :=
    fun i => Real.sq_sqrt (mul_pos hg (cpos i)).le
  obtain ⟨s, sp, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 2 / 5 * Gw :=
    ⟨Real.sqrt (2 / 5 * Gw), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨t, tp, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = 3 / 5 * Gw :=
    ⟨Real.sqrt (3 / 5 * Gw), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨ρ0, h0⟩ := exists_atm wHalo 0 s (hc 0)
  obtain ⟨ρ1, h1⟩ := exists_atm wHalo 1 t (hc 1)
  have b0 : Real.sqrt (Gw * (((0 : ℕ) : ℝ) + 1)) ^ 2 < 3 * s ^ 2 := by
    rw [hV2 0, hs, Nat.cast_zero]
    linarith
  have b1 : 3 * t ^ 2 < Real.sqrt (Gw * (((1 : ℕ) : ℝ) + 1)) ^ 2 := by
    rw [hV2 1, ht, Nat.cast_one]
    linarith
  have f0 : ¬ s ^ 4 < A * 1 := fun hlt =>
    infinite_of wHalo 0 s _ ρ0 sp h0 (hV 0) b0 1 one_pos
      ((h 0 1 (hM 0) s sp ρ0 h0).1 hlt 1 one_pos)
  have f1 : ¬ 11 / 10 * (A * 1) < t ^ 4 := fun hlt =>
    (h 1 1 (hM 1) t tp ρ1 h1).2 hlt 1 one_pos
      (finite_of wHalo 1 t _ ρ1 tp h1 (hV 1) b1 1 one_pos)
  have q0 : s ^ 4 = 4 / 25 * Gw ^ 2 := by
    have e : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [e, hs]
    ring
  have q1 : t ^ 4 = 9 / 25 * Gw ^ 2 := by
    have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [e, ht]
    ring
  have k0 := not_lt.mp f0
  have k1 := not_lt.mp f1
  rw [q0] at k0
  rw [q1] at k1
  have hg2 : 0 < Gw ^ 2 := pow_pos hg 2
  linarith
