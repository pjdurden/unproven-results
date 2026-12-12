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
/-- Baryonic Tully-Fisher law: a single acceleration constant `a` in the MOND window
such that, for every galaxy with total baryonic mass `M` and flat speed `V`,
`a G M ≤ V⁴ ≤ (11/10) a G M`. -/
def Result (w : World) : Prop :=
  ∃ a : ℝ, (1.0e-10 : ℝ) ≤ a ∧ a ≤ (1.5e-10 : ℝ) ∧
    ∀ (i : ℕ) (M V : ℝ),
      Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
      a * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a * w.G * M)

-- @@ Proof
lemma key_id (a G M r L v : ℝ) (ha : 0 < a) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r)
    (horb : v ^ 2 / r = L) :
    v ^ 4 = (L / Real.sqrt (a * (G * M / r ^ 2))) ^ 2 * (a * G * M) := by
  subst horb
  have hx : 0 < a * (G * M / r ^ 2) := mul_pos ha (div_pos (mul_pos hG hM) (pow_pos hr 2))
  rw [div_pow, Real.sq_sqrt hx.le, div_mul_eq_mul_div, eq_div_iff hx.ne']
  ring

lemma bounds_aux (q c Mb Md : ℝ) (hc : 0 ≤ c) (h0 : 0 ≤ Md) (h1 : Md ≤ Mb / 10) :
    q ^ 2 * (c * Mb) ≤ q ^ 2 * (c * (Mb + Md)) ∧
      q ^ 2 * (c * (Mb + Md)) ≤ 11 / 10 * (q ^ 2 * (c * Mb)) := by
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc) hq
  · calc q ^ 2 * (c * (Mb + Md)) ≤ q ^ 2 * (c * (11 / 10 * Mb)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc) hq
      _ = 11 / 10 * (q ^ 2 * (c * Mb)) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨a, ha1, ha2, -, -, hlim, hDM⟩ := h
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  refine ⟨a, ha1, ha2, ?_⟩
  intro i M V hMb hv
  obtain ⟨M', V', hM'pos, -, hMb', -⟩ := w.flat i
  have hM : 0 < M := by rw [tendsto_nhds_unique hMb hMb']; exact hM'pos
  have haG : 0 < a * w.G := mul_pos ha w.hG
  have hr0 : ∀ᶠ r : ℝ in Filter.atTop, 0 < r := Filter.eventually_gt_atTop 0
  have hpos : ∀ᶠ r : ℝ in Filter.atTop, M / 2 < w.Mb i r :=
    hMb.eventually (Ioi_mem_nhds (half_lt_self hM))
  have hup : ∀ᶠ r : ℝ in Filter.atTop, w.Mb i r < 2 * M :=
    hMb.eventually (Iio_mem_nhds (show M < 2 * M by linarith))
  have hx : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hup2 : Filter.Tendsto (fun r : ℝ => w.G * (3 * M) / r ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup2 ?_ ?_
      · exact Filter.Eventually.of_forall (fun r => div_nonneg
          (mul_nonneg w.hG.le (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))) (sq_nonneg r))
      · filter_upwards [hr0, hup] with r hr hu
        have h1 := hDM i r hr
        have h2 : w.G * (w.Mb i r + w.Md i r) ≤ w.G * (3 * M) :=
          mul_le_mul_of_nonneg_left (by linarith [w.Mb_nonneg i r]) w.hG.le
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (sq_nonneg r))
    · filter_upwards [hr0, hpos] with r hr hp
      have hMd0 : 0 ≤ w.Md i r := w.Md_nonneg i r
      have hMe : 0 < w.Mb i r + w.Md i r := by linarith
      exact Set.mem_Ioi.mpr (div_pos (mul_pos w.hG hMe) (pow_pos hr 2))
  have hq : Filter.Tendsto (fun r : ℝ => w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
      Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))) Filter.atTop (nhds 1) :=
    hlim.comp hx
  have hF := (hq.pow 2).mul (hMb.const_mul (a * w.G))
  rw [one_pow, one_mul] at hF
  have hv4 := hv.pow 4
  have hid : ∀ᶠ r : ℝ in Filter.atTop,
      w.v i r ^ 4 = (w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
        Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))) ^ 2 *
        (a * w.G * (w.Mb i r + w.Md i r)) ∧
      0 ≤ w.Md i r ∧ w.Md i r ≤ w.Mb i r / 10 := by
    filter_upwards [hr0, hpos] with r hr hp
    have hMd0 : 0 ≤ w.Md i r := w.Md_nonneg i r
    have hMe : 0 < w.Mb i r + w.Md i r := by linarith
    exact ⟨key_id a w.G _ r _ _ ha w.hG hMe hr (w.orbit i r hr),
      hMd0, hDM i r hr⟩
  constructor
  · refine le_of_tendsto_of_tendsto hF hv4 ?_
    filter_upwards [hid] with r hr
    exact (bounds_aux _ _ _ _ haG.le hr.2.1 hr.2.2).1.trans_eq hr.1.symm
  · refine le_of_tendsto_of_tendsto hv4 (hF.const_mul (11 / 10)) ?_
    filter_upwards [hid] with r hr
    exact hr.1.trans_le (bounds_aux _ _ _ _ haG.le hr.2.1 hr.2.2).2

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨a, ha1, -, h⟩ := h
  have hc : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  obtain ⟨h1, -⟩ := h 0 1 (Real.sqrt Gw) hc flatNewt
  change a * Gw * 1 ≤ Real.sqrt Gw ^ 4 at h1
  have e : Real.sqrt Gw ^ 4 = Gw * Gw := by
    have hs := Real.sq_sqrt Gw_pos.le
    calc Real.sqrt Gw ^ 4 = (Real.sqrt Gw ^ 2) ^ 2 := by ring
      _ = Gw * Gw := by rw [hs]; ring
  rw [e] at h1
  have hlt : Gw < (1.0e-10 : ℝ) := by norm_num [Gw]
  have h2 : Gw * Gw < a * Gw := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt ha1) Gw_pos
  linarith
