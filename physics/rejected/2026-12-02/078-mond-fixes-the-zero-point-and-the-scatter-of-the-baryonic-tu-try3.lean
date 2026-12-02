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
/-- Baryonic Tully-Fisher zero point and scatter: for galaxies with asymptotic baryonic masses
`M, M'` and asymptotic speeds `V, V'`, `V⁴/(G M)` lies in `[1.0e-10, 1.65e-10]` m/s², and the
ratio `V⁴/M` agrees between any two galaxies to within 10%. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ M V M' V' : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds M') →
    Filter.Tendsto (w.v j) Filter.atTop (nhds V') →
    ((1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M) ∧
    V ^ 4 * M' ≤ 11 / 10 * (V' ^ 4 * M)

-- @@ Proof
open Filter

theorem key (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hlim : Tendsto (fun x => w.law x / Real.sqrt (a₀ * x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ)
    (hMb : Tendsto (w.Mb i) atTop (nhds M)) (hv : Tendsto (w.v i) atTop (nhds V)) :
    0 < M ∧ a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a₀ * w.G * M) := by
  obtain ⟨M₀, V₀, hM₀, hV₀, hMb₀, hv₀⟩ := w.flat i
  have hM : 0 < M := by rw [tendsto_nhds_unique hMb hMb₀]; exact hM₀
  have hV : 0 < V := by rw [tendsto_nhds_unique hv hv₀]; exact hV₀
  have hG := w.hG
  have hMbev : ∀ᶠ r in atTop, M / 2 < w.Mb i r := by
    first
      | exact hMb.eventually (eventually_gt_nhds (half_lt_self hM))
      | exact hMb (Ioi_mem_nhds (half_lt_self hM))
      | exact hMb.eventually_const_lt (half_lt_self hM)
  have hvev : ∀ᶠ r in atTop, 0 < w.v i r := by
    first
      | exact hv.eventually (eventually_gt_nhds hV)
      | exact hv (Ioi_mem_nhds hV)
      | exact hv.eventually_const_lt hV
  have h0 : Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have hu := ((hMb.const_mul (11 / 10)).const_mul w.G).mul hinv
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      show (0 : ℝ) ≤ w.G * (w.Mb i r + w.Md i r) / r ^ 2
      exact div_nonneg (mul_nonneg hG.le (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r)))
        (sq_nonneg r)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hd := hDM i r hr
      have hS : w.Mb i r + w.Md i r ≤ 11 / 10 * w.Mb i r := by linarith
      show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ w.G * (11 / 10 * w.Mb i r) * (r ^ 2)⁻¹
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hG.le)
        (inv_nonneg.mpr (sq_nonneg r))
  have hpos : ∀ᶠ r in atTop, 0 < r ∧ 0 < w.Mb i r + w.Md i r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hMbev] with r hr hm
    exact ⟨hr, by linarith [w.Md_nonneg i r]⟩
  have hx : Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
    filter_upwards [hpos] with r hr
    exact Set.mem_Ioi.mpr (div_pos (mul_pos hG hr.2) (pow_pos hr.1 2))
  have hf : Tendsto (fun r => w.v i r ^ 2 / Real.sqrt (a₀ * w.G * (w.Mb i r + w.Md i r)))
      atTop (nhds 1) := by
    refine (hlim.comp hx).congr' ?_
    filter_upwards [hpos] with r hr
    have hs : 0 < Real.sqrt (a₀ * w.G * (w.Mb i r + w.Md i r)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos ha hG) hr.2)
    show w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        / Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))
        = w.v i r ^ 2 / Real.sqrt (a₀ * w.G * (w.Mb i r + w.Md i r))
    rw [← w.orbit i r hr.1]
    have e : a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        = a₀ * w.G * (w.Mb i r + w.Md i r) / r ^ 2 := by ring
    rw [e, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.1.le]
    rw [div_eq_div_iff (div_ne_zero hs.ne' hr.1.ne') hs.ne']
    ring
  have hA : Tendsto (fun r => a₀ * w.G * (w.Mb i r + w.Md i r)) atTop (nhds (V ^ 4)) := by
    have hT := ((hv.pow 2).div hf one_ne_zero).pow 2
    have e : ((V ^ 2 / 1) ^ 2 : ℝ) = V ^ 4 := by ring
    rw [e] at hT
    refine hT.congr' ?_
    filter_upwards [hpos, hvev] with r hr hvr
    have hpS : 0 < a₀ * w.G * (w.Mb i r + w.Md i r) := mul_pos (mul_pos ha hG) hr.2
    have hv2 : w.v i r ^ 2 ≠ 0 := pow_ne_zero 2 hvr.ne'
    show (w.v i r ^ 2 / (w.v i r ^ 2 / Real.sqrt (a₀ * w.G * (w.Mb i r + w.Md i r)))) ^ 2
      = a₀ * w.G * (w.Mb i r + w.Md i r)
    rw [div_div_eq_mul_div, mul_div_right_comm, div_self hv2, one_mul, Real.sq_sqrt hpS.le]
  refine ⟨hM, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hMb.const_mul (a₀ * w.G)) hA (fun r => ?_)
    show a₀ * w.G * w.Mb i r ≤ a₀ * w.G * (w.Mb i r + w.Md i r)
    exact mul_le_mul_of_nonneg_left (by linarith [w.Md_nonneg i r]) (mul_pos ha hG).le
  · refine le_of_tendsto_of_tendsto hA ((hMb.const_mul (a₀ * w.G)).const_mul (11 / 10)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hd := hDM i r hr
    have hS : w.Mb i r + w.Md i r ≤ 11 / 10 * w.Mb i r := by linarith
    show a₀ * w.G * (w.Mb i r + w.Md i r) ≤ 11 / 10 * (a₀ * w.G * w.Mb i r)
    calc a₀ * w.G * (w.Mb i r + w.Md i r) ≤ a₀ * w.G * (11 / 10 * w.Mb i r) :=
          mul_le_mul_of_nonneg_left hS (mul_pos ha hG).le
      _ = 11 / 10 * (a₀ * w.G * w.Mb i r) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨a₀, h1, h2, _, _, hlim, hDM⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) h1
  have hG := w.hG
  intro i j M V M' V' hMb hv hMb' hv'
  obtain ⟨pM, l1, u1⟩ := key w a₀ ha hlim hDM i M V hMb hv
  obtain ⟨pM', l2, _⟩ := key w a₀ ha hlim hDM j M' V' hMb' hv'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (1.0e-10 : ℝ) * w.G * M ≤ a₀ * w.G * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hG.le) pM.le
    linarith
  · have h3 : (11 / 10 : ℝ) * a₀ ≤ 1.65e-10 := by norm_num at h2 ⊢; linarith
    have : 11 / 10 * (a₀ * w.G * M) ≤ (1.65e-10 : ℝ) * w.G * M := by
      calc 11 / 10 * (a₀ * w.G * M) = (11 / 10 * a₀) * (w.G * M) := by ring
        _ ≤ (1.65e-10 : ℝ) * (w.G * M) :=
            mul_le_mul_of_nonneg_right h3 (mul_pos hG pM).le
        _ = (1.65e-10 : ℝ) * w.G * M := by ring
    linarith
  · calc V ^ 4 * M' ≤ (11 / 10 * (a₀ * w.G * M)) * M' :=
          mul_le_mul_of_nonneg_right u1 pM'.le
      _ = 11 / 10 * (M * (a₀ * w.G * M')) := by ring
      _ ≤ 11 / 10 * (M * V' ^ 4) := by
          have := mul_le_mul_of_nonneg_left l2 pM.le
          linarith
      _ = 11 / 10 * (V' ^ 4 * M) := by ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, fun h => ?_⟩
  have h1 := (h 0 0 1 (Real.sqrt Gw) 1 (Real.sqrt Gw)
    tendsto_const_nhds flatNewt tendsto_const_nhds flatNewt).1.1
  have e : Real.sqrt Gw ^ 4 = Gw ^ 2 := by
    calc Real.sqrt Gw ^ 4 = (Real.sqrt Gw ^ 2) ^ 2 := by ring
      _ = Gw ^ 2 := by rw [Real.sq_sqrt Gw_pos.le]
  change (1.0e-10 : ℝ) * Gw * 1 ≤ Real.sqrt Gw ^ 4 at h1
  rw [e] at h1
  norm_num [Gw] at h1
