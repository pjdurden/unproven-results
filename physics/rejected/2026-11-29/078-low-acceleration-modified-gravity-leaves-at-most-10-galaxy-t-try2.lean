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
/-- Universality of the flat-speed / baryonic-mass ratio: for any two galaxies with
limiting baryonic masses `Mi, Mj > 0` and flat speeds `Vi, Vj`,
`Vi⁴ / Mi ≤ 1.1 · Vj⁴ / Mj`, independently of `G` and of any acceleration constant. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (Mi Vi Mj Vj : ℝ), 0 < Mi → 0 < Mj →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds Mi) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds Vi) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds Mj) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds Vj) →
    Vi ^ 4 * Mj ≤ (11 / 10) * (Vj ^ 4 * Mi)

-- @@ Proof
theorem btfrAlg (L r S a G T : ℝ) (hL : L ≠ 0) (hr : r ≠ 0)
    (hss : S ^ 2 = a * (G * T / r ^ 2)) :
    (L * r * S / L) ^ 2 = a * G * T := by
  have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination (r ^ 2 * S ^ 2 * (L * L⁻¹ + 1)) * hLi + r ^ 2 * hss
    + (a * G * T * (r * r⁻¹ + 1)) * hri

theorem btfr_core (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hge : ∀ x : ℝ, 0 < x → x ≤ w.law x)
    (hlim : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ) (hM : 0 < M)
    (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ a₀ * w.G * (M * (11 / 10)) := by
  have hG := w.hG
  have hpos : ∀ᶠ r in Filter.atTop, 0 < r ∧ 0 < w.Mb i r := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hMb.eventually (lt_mem_nhds hM)]
      with r hr hb
    exact ⟨hr, hb⟩
  -- Step 1: the Newtonian acceleration tends to 0
  have hup : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r * (11 / 10)) / r ^ 2)
      Filter.atTop (nhds 0) :=
    ((hMb.mul_const (11 / 10)).const_mul w.G).div_atTop
      (Filter.tendsto_pow_atTop two_ne_zero)
  have hx0 : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with r
      exact div_nonneg (mul_nonneg hG.le (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r)))
        (sq_nonneg r)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have hle : w.Mb i r + w.Md i r ≤ w.Mb i r * (11 / 10) := by
        have := hDM i r hr
        linarith
      show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ w.G * (w.Mb i r * (11 / 10)) / r ^ 2
      rw [div_eq_mul_inv (w.G * (w.Mb i r + w.Md i r)),
        div_eq_mul_inv (w.G * (w.Mb i r * (11 / 10)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hG.le)
        (inv_nonneg.mpr (sq_nonneg r))
  -- Step 2: it approaches 0 from above
  have hxw : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx0, ?_⟩
    filter_upwards [hpos] with r hr
    exact Set.mem_Ioi.mpr (div_pos (mul_pos hG
      (add_pos_of_pos_of_nonneg hr.2 (w.Md_nonneg i r))) (pow_pos hr.1 2))
  -- Step 3: deep-MOND limit along the galaxy
  have hL := hlim.comp hxw
  -- Step 4: exact orbit identity
  have key : ∀ r : ℝ, 0 < r → 0 < w.Mb i r →
      (w.v i r ^ 2 / (w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
        Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)))) ^ 2
        = a₀ * w.G * (w.Mb i r + w.Md i r) := by
    intro r hr hb
    have hx : 0 < w.G * (w.Mb i r + w.Md i r) / r ^ 2 :=
      div_pos (mul_pos hG (add_pos_of_pos_of_nonneg hb (w.Md_nonneg i r))) (pow_pos hr 2)
    have hLp : 0 < w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) :=
      lt_of_lt_of_le hx (hge _ hx)
    have hv2 : w.v i r ^ 2 = w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) * r :=
      (div_eq_iff hr.ne').mp (w.orbit i r hr)
    rw [hv2, div_div_eq_mul_div]
    exact btfrAlg _ r _ a₀ w.G (w.Mb i r + w.Md i r) hLp.ne' hr.ne'
      (Real.sq_sqrt (mul_pos ha hx).le)
  -- Step 5: a₀ G (Mb + Md) → V⁴
  have hlimit := ((hv.pow 2).div hL one_ne_zero).pow 2
  have e : (V ^ 2 / 1) ^ 2 = V ^ 4 := by ring
  rw [e] at hlimit
  have hT : Filter.Tendsto (fun r => a₀ * w.G * (w.Mb i r + w.Md i r)) Filter.atTop
      (nhds (V ^ 4)) := by
    refine hlimit.congr' ?_
    filter_upwards [hpos] with r hr
    exact key r hr.1 hr.2
  -- Step 6: squeeze between Mb and 1.1 Mb
  have hlow : Filter.Tendsto (fun r => a₀ * w.G * w.Mb i r) Filter.atTop
      (nhds (a₀ * w.G * M)) :=
    hMb.const_mul (a₀ * w.G)
  have hhigh : Filter.Tendsto (fun r => a₀ * w.G * (w.Mb i r * (11 / 10))) Filter.atTop
      (nhds (a₀ * w.G * (M * (11 / 10)))) :=
    (hMb.mul_const (11 / 10)).const_mul (a₀ * w.G)
  have haG : 0 ≤ a₀ * w.G := (mul_pos ha hG).le
  constructor
  · refine le_of_tendsto_of_tendsto' hlow hT (fun r => ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (w.Md_nonneg i r)) haG
  · refine le_of_tendsto_of_tendsto hT hhigh ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have := hDM i r hr
    exact mul_le_mul_of_nonneg_left (by linarith) haG

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨a₀, ha1, _, hge, _, hlim, hDM⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  intro i j Mi Vi Mj Vj hMi hMj hbi hvi hbj hvj
  obtain ⟨_, ui⟩ := btfr_core w a₀ ha hge hlim hDM i Mi Vi hMi hbi hvi
  obtain ⟨lj, _⟩ := btfr_core w a₀ ha hge hlim hDM j Mj Vj hMj hbj hvj
  -- Step 7: the common a₀ and G cancel
  have h1 : Vi ^ 4 * Mj ≤ a₀ * w.G * (Mi * (11 / 10)) * Mj :=
    mul_le_mul_of_nonneg_right ui hMj.le
  have h2 : a₀ * w.G * Mj * ((11 / 10) * Mi) ≤ Vj ^ 4 * ((11 / 10) * Mi) :=
    mul_le_mul_of_nonneg_right lj (mul_pos (by norm_num) hMi).le
  calc Vi ^ 4 * Mj ≤ a₀ * w.G * (Mi * (11 / 10)) * Mj := h1
    _ = a₀ * w.G * Mj * ((11 / 10) * Mi) := by ring
    _ ≤ Vj ^ 4 * ((11 / 10) * Mi) := h2
    _ = (11 / 10) * (Vj ^ 4 * Mi) := by ring

theorem orbitMulti (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    Real.sqrt (Gw / r + Gw * c) ^ 2 / r = Gw * (1 + c * max r 0) / r ^ 2 := by
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  rw [Real.sq_sqrt (add_nonneg (div_nonneg Gw_pos.le hr.le) (mul_nonneg Gw_pos.le hc)),
    max_eq_left hr.le]
  linear_combination (-(Gw * c * r⁻¹)) * hri

theorem flatMulti (c : ℝ) : Filter.Tendsto (fun r : ℝ => Real.sqrt (Gw / r + Gw * c))
    Filter.atTop (nhds (Real.sqrt (Gw * c))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const (Gw * c))
  rw [zero_add] at h2
  exact h2

/-- Newtonian world with equal baryonic galaxies but halos of different strength. -/
def wMulti : World where
  G := Gw
  hG := Gw_pos
  Mb := fun _ _ => 1
  Md := fun i r => ((i : ℝ) + 1) * max r 0
  v := fun i r => Real.sqrt (Gw / r + Gw * ((i : ℝ) + 1))
  law := id
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun i r => mul_nonneg (by positivity) (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitMulti ((i : ℝ) + 1) r (by positivity) hr
  flat := fun i => ⟨1, Real.sqrt (Gw * ((i : ℝ) + 1)), one_pos,
    Real.sqrt_pos.mpr (mul_pos Gw_pos (by positivity)), tendsto_const_nhds, flatMulti _⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wMulti, fun h => ?_⟩
  unfold Result at h
  have h1 := h 1 0 1 (Real.sqrt (Gw * (((1 : ℕ) : ℝ) + 1))) 1
    (Real.sqrt (Gw * (((0 : ℕ) : ℝ) + 1))) one_pos one_pos tendsto_const_nhds
    (flatMulti (((1 : ℕ) : ℝ) + 1)) tendsto_const_nhds (flatMulti (((0 : ℕ) : ℝ) + 1))
  have hA : Real.sqrt (Gw * (((1 : ℕ) : ℝ) + 1)) ^ 2 = Gw * (((1 : ℕ) : ℝ) + 1) :=
    Real.sq_sqrt (mul_nonneg Gw_pos.le (by positivity))
  have hB : Real.sqrt (Gw * (((0 : ℕ) : ℝ) + 1)) ^ 2 = Gw * (((0 : ℕ) : ℝ) + 1) :=
    Real.sq_sqrt (mul_nonneg Gw_pos.le (by positivity))
  have h4 : ∀ s : ℝ, s ^ 4 = (s ^ 2) ^ 2 := fun s => by ring
  rw [h4, h4, hA, hB] at h1
  norm_num [Gw] at h1
