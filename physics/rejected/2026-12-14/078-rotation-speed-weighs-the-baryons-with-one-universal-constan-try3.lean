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
/-- One universal constant `κ` (with `κ / G` in the MOND window) converts the asymptotic
baryonic mass `M` of every galaxy into its asymptotic flat speed `V`, to within 10%:
`κ M ≤ V⁴ ≤ 1.1 κ M`. -/
def Result (w : World) : Prop :=
  ∃ κ : ℝ, (1.0e-10 : ℝ) * w.G ≤ κ ∧ κ ≤ (1.5e-10 : ℝ) * w.G ∧
    ∀ (i : ℕ) (M V : ℝ),
      Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
      κ * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (κ * M)

-- @@ Proof
theorem tf_bounds (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hzero : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ) (hM : 0 < M) (hV : 0 < V)
    (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a₀ * w.G * M) := by
  have hG := w.hG
  have ev1 : ∀ᶠ r in Filter.atTop, M / 2 < w.Mb i r :=
    hMb.eventually (eventually_gt_nhds (show M / 2 < M by linarith))
  have ev2 : ∀ᶠ r in Filter.atTop, w.Mb i r < M + 1 :=
    hMb.eventually (eventually_lt_nhds (show M < M + 1 by linarith))
  have ev0 : ∀ᶠ r : ℝ in Filter.atTop, 0 < r := Filter.eventually_gt_atTop 0
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 11 / 10 * (M + 1) := ⟨_, rfl⟩
  -- Step 3: the Newtonian acceleration of the total enclosed mass tends to 0⁺
  have hx0 : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
    have hr2 : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop := by
      first
        | exact Filter.tendsto_pow_atTop two_ne_zero
        | exact Filter.tendsto_atTop_mono'  Filter.atTop
            ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun r hr => by
              show r ≤ r ^ 2
              nlinarith) Filter.tendsto_id
    have hup : Filter.Tendsto (fun r : ℝ => w.G * C / r ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hr2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [ev0] with r hr
      exact div_nonneg (mul_nonneg hG.le (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r)))
        (sq_nonneg r)
    · filter_upwards [ev0, ev2] with r hr h2
      have hd := hDM i r hr
      have hTC : w.Mb i r + w.Md i r ≤ C := by rw [hC]; linarith
      show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ w.G * C / r ^ 2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTC hG.le)
        (inv_nonneg.mpr (sq_nonneg r))
  have hxpos : ∀ᶠ r in Filter.atTop,
      w.G * (w.Mb i r + w.Md i r) / r ^ 2 ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [ev1, ev0] with r h1 hr
    have hT : 0 < w.Mb i r + w.Md i r := by
      have := w.Md_nonneg i r
      linarith
    exact Set.mem_Ioi.mpr (div_pos (mul_pos hG hT) (pow_pos hr 2))
  have hxw : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    first
      | exact tendsto_nhdsWithin_iff.mpr ⟨hx0, hxpos⟩
      | exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx0 hxpos
  -- Step 4: deep-MOND limit along the galaxy
  have hcomp := hzero.comp hxw
  -- Step 5: rewrite with the orbit equation
  have hR : Filter.Tendsto
      (fun r => w.v i r ^ 2 / Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r))))
      Filter.atTop (nhds 1) := by
    refine hcomp.congr' ?_
    filter_upwards [ev0, ev1] with r hr h1
    have hT : 0 < w.Mb i r + w.Md i r := by
      have := w.Md_nonneg i r
      linarith
    have hs : 0 < Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r))) :=
      Real.sqrt_pos.mpr (mul_pos ha (mul_pos hG hT))
    have hs' := hs.ne'
    have hr' := hr.ne'
    show w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
        Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))
      = w.v i r ^ 2 / Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r)))
    rw [← w.orbit i r hr]
    have e : a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        = a₀ * (w.G * (w.Mb i r + w.Md i r)) / r ^ 2 := by ring
    rw [e, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
    first
      | (field_simp; done)
      | (field_simp; ring)
      | rw [div_div_div_cancel_right₀ hr']
  -- Step 6: √(a₀ G T) → V², hence a₀ G T → V⁴
  have hv2 : Filter.Tendsto (fun r => w.v i r ^ 2) Filter.atTop (nhds (V ^ 2)) := hv.pow 2
  have hS : Filter.Tendsto (fun r => Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r))))
      Filter.atTop (nhds (V ^ 2 / 1)) := by
    refine (hv2.div hR one_ne_zero).congr' ?_
    filter_upwards [ev1, hv.eventually (eventually_gt_nhds hV)] with r h1 hvr
    have hT : 0 < w.Mb i r + w.Md i r := by
      have := w.Md_nonneg i r
      linarith
    have hs : 0 < Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r))) :=
      Real.sqrt_pos.mpr (mul_pos ha (mul_pos hG hT))
    have hs' := hs.ne'
    have hv' : w.v i r ^ 2 ≠ 0 := (pow_pos hvr 2).ne'
    show w.v i r ^ 2 / (w.v i r ^ 2 / Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r))))
      = Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r)))
    first
      | (field_simp; done)
      | (field_simp; ring)
      | rw [div_div_cancel₀ hv']
  have hW : Filter.Tendsto (fun r => a₀ * (w.G * (w.Mb i r + w.Md i r)))
      Filter.atTop (nhds ((V ^ 2 / 1) ^ 2)) := by
    refine (hS.pow 2).congr' ?_
    filter_upwards [ev0] with r _
    exact Real.sq_sqrt (mul_nonneg ha.le (mul_nonneg hG.le
      (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))))
  -- Step 7: pass the 10% sandwich to the limit
  have hlo : a₀ * w.G * M ≤ (V ^ 2 / 1) ^ 2 :=
    le_of_tendsto_of_tendsto' (hMb.const_mul (a₀ * w.G)) hW (fun r => by
      show a₀ * w.G * w.Mb i r ≤ a₀ * (w.G * (w.Mb i r + w.Md i r))
      have := w.Md_nonneg i r
      nlinarith [mul_nonneg (mul_pos ha hG).le this])
  have hhi : (V ^ 2 / 1) ^ 2 ≤ 11 / 10 * (a₀ * w.G * M) := by
    have hc := (hMb.const_mul (a₀ * w.G)).const_mul (11 / 10 : ℝ)
    refine le_of_tendsto_of_tendsto hW hc ?_
    filter_upwards [ev0] with r hr
    have hd := hDM i r hr
    show a₀ * (w.G * (w.Mb i r + w.Md i r)) ≤ 11 / 10 * (a₀ * w.G * w.Mb i r)
    nlinarith [mul_nonneg (mul_pos ha hG).le (sub_nonneg.mpr hd)]
  have e : (V ^ 2 / 1) ^ 2 = V ^ 4 := by rw [div_one]; ring
  rw [e] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨a₀, h1, h2, _, _, hzero, hDM⟩ := h
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) h1
  refine ⟨a₀ * w.G, mul_le_mul_of_nonneg_right h1 w.hG.le,
    mul_le_mul_of_nonneg_right h2 w.hG.le, ?_⟩
  intro i M V hM hV
  obtain ⟨M', V', hM'pos, hV'pos, hMb', hv'⟩ := w.flat i
  have eM : M = M' := tendsto_nhds_unique hM hMb'
  have eV : V = V' := tendsto_nhds_unique hV hv'
  rw [← eM] at hM'pos
  rw [← eV] at hV'pos
  exact tf_bounds w a₀ ha hzero hDM i M V hM'pos hV'pos hM hV

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  rintro ⟨κ, hκ1, _, h⟩
  have h1 := (h 0 1 (Real.sqrt Gw) tendsto_const_nhds flatNewt).1
  have e : Real.sqrt Gw ^ 4 = Gw ^ 2 := by
    have := Real.sq_sqrt Gw_pos.le
    calc Real.sqrt Gw ^ 4 = (Real.sqrt Gw ^ 2) ^ 2 := by ring
      _ = Gw ^ 2 := by rw [this]
  rw [e] at h1
  change (1.0e-10 : ℝ) * Gw ≤ κ at hκ1
  have hnum : Gw ^ 2 < (1.0e-10 : ℝ) * Gw := by norm_num [Gw]
  linarith
