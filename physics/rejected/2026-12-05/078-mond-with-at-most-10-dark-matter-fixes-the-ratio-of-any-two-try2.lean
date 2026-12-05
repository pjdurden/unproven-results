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
/-- Galaxy-to-galaxy baryonic Tully-Fisher rigidity: for any two galaxies with total
baryonic masses `Mi`, `Mj` and asymptotic flat speeds `Vi`, `Vj`,
`Mi · Vj⁴ ≤ 1.1 · Mj · Vi⁴`. It needs no calibration of `a₀` or `G`. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ Mi Mj Vi Vj : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds Mi) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds Vi) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds Mj) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds Vj) →
    Mi * Vj ^ 4 ≤ (11 / 10 : ℝ) * Mj * Vi ^ 4

-- @@ Proof
def xN (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * (w.Mb i r + w.Md i r) / r ^ 2

theorem alg4 (v r L s Q a X GS : ℝ) (hv2 : v ^ 2 = L * r) (hQs : Q * s = L)
    (hs2 : s ^ 2 = a * X) (hX : a * X * r ^ 2 = GS) : v ^ 4 = Q ^ 2 * GS := by
  calc v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = (Q * s * r) ^ 2 := by rw [hv2, ← hQs]
    _ = Q ^ 2 * (s ^ 2 * r ^ 2) := by ring
    _ = Q ^ 2 * GS := by rw [hs2, hX]

theorem btf_bounds (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hlim : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ)
    (hM : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hV : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    0 ≤ M ∧ a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a₀ * w.G * M) := by
  obtain ⟨M', V', hM'pos, _, hM', _⟩ := w.flat i
  have hMeq : M = M' := tendsto_nhds_unique hM hM'
  have hMpos : 0 < M := by rw [hMeq]; exact hM'pos
  have hb1 : ∀ᶠ r in Filter.atTop, M / 2 < w.Mb i r :=
    hM.eventually (lt_mem_nhds (by linarith : M / 2 < M))
  have hb2 : ∀ᶠ r in Filter.atTop, w.Mb i r < M + 1 :=
    hM.eventually (gt_mem_nhds (by linarith : M < M + 1))
  have hS_ev : ∀ᶠ r in Filter.atTop, 0 < r ∧ M / 2 < w.Mb i r ∧ w.Mb i r < M + 1 :=
    (Filter.eventually_gt_atTop 0).and (hb1.and hb2)
  have hpow : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop := by
    first
    | exact Filter.tendsto_pow_atTop two_ne_zero
    | exact Filter.tendsto_pow_atTop (by norm_num)
    | exact tendsto_pow_atTop two_ne_zero
  have hC : Filter.Tendsto (fun r : ℝ => w.G * (11 / 10 * (M + 1)) / r ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hx0 : Filter.Tendsto (fun r => xN w i r) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
    · filter_upwards [hS_ev] with r _
      show (0 : ℝ) ≤ w.G * (w.Mb i r + w.Md i r) / r ^ 2
      exact div_nonneg (mul_nonneg w.hG.le (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r)))
        (sq_nonneg r)
    · filter_upwards [hS_ev] with r hr
      obtain ⟨hr0, _, hr2⟩ := hr
      have hd := hDM i r hr0
      have hb := w.Mb_nonneg i r
      have hsum : w.Mb i r + w.Md i r ≤ 11 / 10 * (M + 1) := by linarith
      show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ w.G * (11 / 10 * (M + 1)) / r ^ 2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum w.hG.le)
        (inv_nonneg.mpr (sq_nonneg r))
  have hxw : Filter.Tendsto (fun r => xN w i r) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx0, ?_⟩
    filter_upwards [hS_ev] with r hr
    obtain ⟨hr0, hr1, _⟩ := hr
    have := w.Md_nonneg i r
    show (0 : ℝ) < w.G * (w.Mb i r + w.Md i r) / r ^ 2
    exact div_pos (mul_pos w.hG (by linarith)) (pow_pos hr0 2)
  have hq : Filter.Tendsto (fun r => w.law (xN w i r) / Real.sqrt (a₀ * xN w i r))
      Filter.atTop (nhds 1) := hlim.comp hxw
  have hid : ∀ᶠ r in Filter.atTop, (w.v i r) ^ 4
      = (w.law (xN w i r) / Real.sqrt (a₀ * xN w i r)) ^ 2
        * (a₀ * w.G * (w.Mb i r + w.Md i r)) := by
    filter_upwards [hS_ev] with r hr
    obtain ⟨hr0, hr1, _⟩ := hr
    have hr' : r ≠ 0 := hr0.ne'
    have := w.Md_nonneg i r
    have hXpos : 0 < xN w i r := by
      show (0 : ℝ) < w.G * (w.Mb i r + w.Md i r) / r ^ 2
      exact div_pos (mul_pos w.hG (by linarith)) (pow_pos hr0 2)
    have hs : 0 < Real.sqrt (a₀ * xN w i r) := Real.sqrt_pos.mpr (mul_pos ha hXpos)
    have hv2 : (w.v i r) ^ 2 = w.law (xN w i r) * r :=
      (div_eq_iff hr').mp (w.orbit i r hr0)
    have hQs : w.law (xN w i r) / Real.sqrt (a₀ * xN w i r) * Real.sqrt (a₀ * xN w i r)
        = w.law (xN w i r) := by
      first
      | exact div_mul_cancel₀ _ hs.ne'
      | (rw [div_mul_eq_mul_div, mul_div_assoc, div_self hs.ne', mul_one]; done)
      | field_simp
    have hs2 : Real.sqrt (a₀ * xN w i r) ^ 2 = a₀ * xN w i r :=
      Real.sq_sqrt (mul_pos ha hXpos).le
    have hX : a₀ * xN w i r * r ^ 2 = a₀ * w.G * (w.Mb i r + w.Md i r) := by
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr'
      show a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2) * r ^ 2 = _
      first
      | (rw [mul_assoc, div_mul_cancel₀ _ hr2, ← mul_assoc]; done)
      | (field_simp; done)
      | (field_simp; ring)
    exact alg4 _ _ _ _ _ _ _ _ hv2 hQs hs2 hX
  have hlow : Filter.Tendsto (fun r => (w.law (xN w i r) / Real.sqrt (a₀ * xN w i r)) ^ 2
      * (a₀ * w.G * w.Mb i r)) Filter.atTop (nhds (1 ^ 2 * (a₀ * w.G * M))) :=
    (hq.pow 2).mul (tendsto_const_nhds.mul hM)
  have hupF : Filter.Tendsto (fun r => (w.law (xN w i r) / Real.sqrt (a₀ * xN w i r)) ^ 2
      * (11 / 10 * (a₀ * w.G) * w.Mb i r)) Filter.atTop
      (nhds (1 ^ 2 * (11 / 10 * (a₀ * w.G) * M))) :=
    (hq.pow 2).mul (tendsto_const_nhds.mul hM)
  have hV4 : Filter.Tendsto (fun r => (w.v i r) ^ 4) Filter.atTop (nhds (V ^ 4)) := hV.pow 4
  have hc : 0 ≤ a₀ * w.G := (mul_pos ha w.hG).le
  have h1 : 1 ^ 2 * (a₀ * w.G * M) ≤ V ^ 4 := by
    refine le_of_tendsto_of_tendsto hlow hV4 ?_
    filter_upwards [hS_ev, hid] with r _ hidr
    rw [hidr]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith [w.Md_nonneg i r]) hc) (sq_nonneg _)
  have h2 : V ^ 4 ≤ 1 ^ 2 * (11 / 10 * (a₀ * w.G) * M) := by
    refine le_of_tendsto_of_tendsto hV4 hupF ?_
    filter_upwards [hS_ev, hid] with r hr hidr
    rw [hidr]
    have hd := hDM i r hr.1
    have hle : a₀ * w.G * (w.Mb i r + w.Md i r) ≤ 11 / 10 * (a₀ * w.G) * w.Mb i r := by
      calc a₀ * w.G * (w.Mb i r + w.Md i r) ≤ a₀ * w.G * (11 / 10 * w.Mb i r) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
        _ = 11 / 10 * (a₀ * w.G) * w.Mb i r := by ring
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  refine ⟨hMpos.le, ?_, ?_⟩
  · calc a₀ * w.G * M = 1 ^ 2 * (a₀ * w.G * M) := by ring
      _ ≤ V ^ 4 := h1
  · calc V ^ 4 ≤ 1 ^ 2 * (11 / 10 * (a₀ * w.G) * M) := h2
      _ = 11 / 10 * (a₀ * w.G * M) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨a₀, ha1, _, _, _, hlim, hDM⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  intro i j Mi Mj Vi Vj hMi hVi hMj hVj
  obtain ⟨hMi0, hi1, _⟩ := btf_bounds w a₀ ha hlim hDM i Mi Vi hMi hVi
  obtain ⟨hMj0, _, hj2⟩ := btf_bounds w a₀ ha hlim hDM j Mj Vj hMj hVj
  calc Mi * Vj ^ 4 ≤ Mi * (11 / 10 * (a₀ * w.G * Mj)) := mul_le_mul_of_nonneg_left hj2 hMi0
    _ = 11 / 10 * Mj * (a₀ * w.G * Mi) := by ring
    _ ≤ 11 / 10 * Mj * Vi ^ 4 :=
        mul_le_mul_of_nonneg_left hi1 (mul_nonneg (by norm_num) hMj0)

theorem orbitFam (i : ℕ) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw * ((i : ℝ) + 1) / r + Gw) ^ 2 / r
      = Gw * (((i : ℝ) + 1) + max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  have hi : (0 : ℝ) ≤ (i : ℝ) + 1 :=
    le_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) one_pos)
  rw [Real.sq_sqrt (add_nonneg (div_nonneg (mul_nonneg Gw_pos.le hi) hr.le) Gw_pos.le),
    max_eq_left hr.le]
  first
  | (field_simp; ring)
  | field_simp
  | (rw [eq_div_iff (pow_ne_zero 2 hr')]; field_simp; ring)

theorem flatFam (i : ℕ) : Filter.Tendsto
    (fun r : ℝ => Real.sqrt (Gw * ((i : ℝ) + 1) / r + Gw))
    Filter.atTop (nhds (Real.sqrt Gw)) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw * ((i : ℝ) + 1) / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const Gw)
  rw [zero_add] at h2
  exact h2

/-- Newtonian family: galaxy `n` has baryonic mass `n + 1`, a growing halo, and the same
flat speed `√G` for every `n`. -/
def wFam : World where
  G := Gw
  hG := Gw_pos
  Mb := fun i _ => (i : ℝ) + 1
  Md := fun _ r => max r 0
  v := fun i r => Real.sqrt (Gw * ((i : ℝ) + 1) / r + Gw)
  law := id
  Mb_nonneg := fun i _ => le_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) one_pos)
  Md_nonneg := fun _ r => le_max_right r 0
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitFam i r hr
  flat := fun i => ⟨(i : ℝ) + 1, Real.sqrt Gw,
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) one_pos, Real.sqrt_pos.mpr Gw_pos,
    tendsto_const_nhds, flatFam i⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wFam, ?_⟩
  intro h
  unfold Result at h
  have hV : (0 : ℝ) < Real.sqrt Gw ^ 4 := pow_pos (Real.sqrt_pos.mpr Gw_pos) 4
  have h1 := h 1 0 (((1 : ℕ) : ℝ) + 1) (((0 : ℕ) : ℝ) + 1) (Real.sqrt Gw) (Real.sqrt Gw)
    tendsto_const_nhds (flatFam 1) tendsto_const_nhds (flatFam 0)
  rw [Nat.cast_one, Nat.cast_zero] at h1
  linarith
