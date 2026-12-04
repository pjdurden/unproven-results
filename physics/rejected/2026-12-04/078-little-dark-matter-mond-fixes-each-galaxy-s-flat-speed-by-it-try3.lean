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
/-- For every galaxy with asymptotic baryonic mass `M > 0` and asymptotic rotation speed `V`:
its dark mass converges to a finite `D` with `0 ≤ D ≤ M/10`, and
`1.0e-10 · G(M+D) ≤ V⁴ ≤ 1.5e-10 · G(M+D)` (a numerically pinned speed-mass law). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) → 0 < M →
    ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ M / 10 ∧
      (1.0e-10 : ℝ) * (w.G * (M + D)) ≤ V ^ 4 ∧
      V ^ 4 ≤ (1.5e-10 : ℝ) * (w.G * (M + D))

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH i M V hM hV hMpos
  obtain ⟨a, ha1, ha2, hge, _, hzero, hDM⟩ := hH
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have hG := w.hG
  have hEvMb : ∀ᶠ r in Filter.atTop, M / 2 < w.Mb i r :=
    hM.eventually (lt_mem_nhds (by linarith))
  have hEvMb2 : ∀ᶠ r in Filter.atTop, w.Mb i r < M + 1 :=
    hM.eventually (gt_mem_nhds (by linarith))
  have hEvPos : ∀ᶠ r : ℝ in Filter.atTop, 0 < r := Filter.eventually_gt_atTop 0
  have hxpos : ∀ᶠ r in Filter.atTop,
      0 < w.G * (w.Mb i r + w.Md i r) / r ^ 2 := by
    filter_upwards [hEvPos, hEvMb] with r hr hb
    have := w.Md_nonneg i r
    exact div_pos (mul_pos hG (by linarith)) (pow_pos hr 2)
  have hx0 : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun r : ℝ => w.G * (11 / 10 * (M + 1)) / r ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hxpos] with r h using h.le
    · filter_upwards [hEvPos, hEvMb2] with r hr hb
      have h1 := hDM i r hr
      have h2 : w.Mb i r + w.Md i r ≤ 11 / 10 * (M + 1) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hG.le
      first
        | exact div_le_div_of_nonneg_right h3 (sq_nonneg r)
        | exact (div_le_div_iff_of_pos_right (pow_pos hr 2)).mpr h3
        | (gcongr; exact hG.le)
  have hx : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hxpos.mono fun r h => Set.mem_Ioi.mpr h⟩
  have hq : Filter.Tendsto
      (fun r => w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
        Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)))
      Filter.atTop (nhds 1) := hzero.comp hx
  have hv2 : Filter.Tendsto (fun r => w.v i r ^ 2) Filter.atTop (nhds (V ^ 2)) := hV.pow 2
  have hs : Filter.Tendsto (fun r => Real.sqrt (a * w.G * (w.Mb i r + w.Md i r)))
      Filter.atTop (nhds (V ^ 2)) := by
    have h := hv2.div hq one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hEvPos, hEvMb, hxpos] with r hr hb hxr
    show w.v i r ^ 2 / (w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
        Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)))
      = Real.sqrt (a * w.G * (w.Mb i r + w.Md i r))
    have hr' : r ≠ 0 := hr.ne'
    have hT : 0 < w.Mb i r + w.Md i r := by have := w.Md_nonneg i r; linarith
    have hS : 0 < Real.sqrt (a * w.G * (w.Mb i r + w.Md i r)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos ha hG) hT)
    have hS' : Real.sqrt (a * w.G * (w.Mb i r + w.Md i r)) ≠ 0 := hS.ne'
    have hlaw : w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) = w.v i r ^ 2 / r :=
      (w.orbit i r hr).symm
    have hlawpos : 0 < w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) :=
      lt_of_lt_of_le hxr (hge _ hxr)
    have e : w.v i r ^ 2 = w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) * r := by
      rw [hlaw]; field_simp
    have hv : 0 < w.v i r ^ 2 := by rw [e]; exact mul_pos hlawpos hr
    have hv' : w.v i r ^ 2 ≠ 0 := hv.ne'
    have hv1 : w.v i r ≠ 0 := fun h0 => by rw [h0] at hv; norm_num at hv
    have hsq : Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))
        = Real.sqrt (a * w.G * (w.Mb i r + w.Md i r)) / r := by
      rw [show a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
          = a * w.G * (w.Mb i r + w.Md i r) / r ^ 2 by ring,
        Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [hlaw, hsq]
    field_simp
    try ring
    try exact mul_inv_cancel₀ hv1
  have hT4 : Filter.Tendsto (fun r => a * w.G * (w.Mb i r + w.Md i r))
      Filter.atTop (nhds ((V ^ 2) ^ 2)) := by
    refine (hs.pow 2).congr' ?_
    filter_upwards [hEvPos, hEvMb] with r hr hb
    have := w.Md_nonneg i r
    show Real.sqrt (a * w.G * (w.Mb i r + w.Md i r)) ^ 2 = a * w.G * (w.Mb i r + w.Md i r)
    exact Real.sq_sqrt (mul_pos (mul_pos ha hG) (by linarith)).le
  have haG : a * w.G ≠ 0 := (mul_pos ha hG).ne'
  have ha' : a ≠ 0 := ha.ne'
  have hG' : w.G ≠ 0 := hG.ne'
  have hTot : Filter.Tendsto (fun r => w.Mb i r + w.Md i r)
      Filter.atTop (nhds ((V ^ 2) ^ 2 / (a * w.G))) := by
    refine (hT4.div_const (a * w.G)).congr (fun r => ?_)
    show a * w.G * (w.Mb i r + w.Md i r) / (a * w.G) = w.Mb i r + w.Md i r
    first
      | exact mul_div_cancel_left₀ _ haG
      | (field_simp; try ring)
  have hMd : Filter.Tendsto (w.Md i) Filter.atTop (nhds ((V ^ 2) ^ 2 / (a * w.G) - M)) :=
    (hTot.sub hM).congr (fun r => by
      show w.Mb i r + w.Md i r - w.Mb i r = w.Md i r
      ring)
  have hD0 : 0 ≤ (V ^ 2) ^ 2 / (a * w.G) - M :=
    ge_of_tendsto' hMd (fun r => w.Md_nonneg i r)
  have hDle : (V ^ 2) ^ 2 / (a * w.G) - M ≤ M / 10 := by
    refine le_of_tendsto_of_tendsto hMd (hM.div_const 10) ?_
    filter_upwards [hEvPos] with r hr using hDM i r hr
  have hGMD : 0 ≤ w.G * (M + ((V ^ 2) ^ 2 / (a * w.G) - M)) :=
    mul_nonneg hG.le (by linarith)
  have key : V ^ 4 = a * (w.G * (M + ((V ^ 2) ^ 2 / (a * w.G) - M))) := by
    have e : M + ((V ^ 2) ^ 2 / (a * w.G) - M) = (V ^ 2) ^ 2 / (a * w.G) := by ring
    rw [e]
    field_simp
    try ring
  refine ⟨(V ^ 2) ^ 2 / (a * w.G) - M, hMd, hD0, hDle, ?_, ?_⟩
  · rw [key]; exact mul_le_mul_of_nonneg_right ha1 hGMD
  · rw [key]; exact mul_le_mul_of_nonneg_right ha2 hGMD

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  obtain ⟨D, _, hD0, _, hlow, _⟩ :=
    h 0 1 (Real.sqrt Gw) tendsto_const_nhds flatNewt one_pos
  change (1.0e-10 : ℝ) * (Gw * (1 + D)) ≤ Real.sqrt Gw ^ 4 at hlow
  have h4 : Real.sqrt Gw ^ 4 = Gw ^ 2 := by
    have e : Real.sqrt Gw ^ 4 = (Real.sqrt Gw ^ 2) ^ 2 := by ring
    rw [e, Real.sq_sqrt Gw_pos.le]
  rw [h4] at hlow
  have hG1 : Gw < 1.0e-10 := by norm_num [Gw]
  nlinarith [mul_pos Gw_pos (sub_pos.mpr hG1), mul_nonneg Gw_pos.le hD0]
