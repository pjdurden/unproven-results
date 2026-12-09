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
/-- Speed-ratio law: for any two galaxies whose baryonic masses converge to `M, N > 0`
and whose rotation speeds converge to `V, U`, we have `V⁴ N ≤ 1.1 · U⁴ M`
(and symmetrically), with no dependence on `G`, on any acceleration scale, or on units. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (M N V U : ℝ), 0 < M → 0 < N →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds N) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds U) →
    V ^ 4 * N ≤ (11 / 10 : ℝ) * U ^ 4 * M

-- @@ Proof
open Filter

def xacc (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * (w.Mb i r + w.Md i r) / r ^ 2

theorem ident (w : World) (a₀ : ℝ) (ha : 0 < a₀) (i : ℕ) (r : ℝ) (hr : 0 < r)
    (hx : 0 < xacc w i r) :
    w.v i r ^ 4 = (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2
      * (a₀ * w.G * (w.Mb i r + w.Md i r)) := by
  have ho : w.v i r ^ 2 / r = w.law (xacc w i r) := w.orbit i r hr
  have hv2 : w.v i r ^ 2 = w.law (xacc w i r) * r := (div_eq_iff hr.ne').mp ho
  have hax : 0 < a₀ * xacc w i r := mul_pos ha hx
  have hq2 : (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2 * (a₀ * xacc w i r)
      = w.law (xacc w i r) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hax.le, div_mul_eq_mul_div, mul_div_assoc,
      div_self hax.ne', mul_one]
  have hxr : xacc w i r * r ^ 2 = w.G * (w.Mb i r + w.Md i r) := by
    unfold xacc
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (pow_ne_zero 2 hr.ne'), mul_one]
  linear_combination (w.v i r ^ 2 + w.law (xacc w i r) * r) * hv2 - r ^ 2 * hq2
    + (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2 * a₀ * hxr

theorem btf (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hlim : Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ) (hM : 0 < M)
    (hMb : Tendsto (w.Mb i) atTop (nhds M)) (hV : Tendsto (w.v i) atTop (nhds V)) :
    a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ a₀ * w.G * (11 / 10) * M := by
  have hev : ∀ᶠ r in atTop, 0 < r ∧ M / 2 < w.Mb i r :=
    (eventually_gt_atTop 0).and (hMb.eventually (eventually_gt_nhds (half_lt_self hM)))
  have hxpos : ∀ r, 0 < r → M / 2 < w.Mb i r → 0 < xacc w i r := by
    intro r hr hm
    unfold xacc
    have := w.Md_nonneg i r
    exact div_pos (mul_pos w.hG (by linarith)) (pow_pos hr 2)
  have hinv : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hup0 : Tendsto (fun r => w.G * (11 / 10) * (w.Mb i r * (r ^ 2)⁻¹))
      atTop (nhds 0) := by
    have h := (hMb.mul hinv).const_mul (w.G * (11 / 10))
    rw [mul_zero, mul_zero] at h
    exact h
  have hx0 : Tendsto (xacc w i) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hup0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
      show 0 ≤ xacc w i r
      unfold xacc
      exact div_nonneg (mul_nonneg w.hG.le
        (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))) (sq_nonneg r)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      show xacc w i r ≤ w.G * (11 / 10) * (w.Mb i r * (r ^ 2)⁻¹)
      have hT : w.Mb i r + w.Md i r ≤ 11 / 10 * w.Mb i r := by linarith [hDM i r hr]
      have hi : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg r)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT w.hG.le) hi
      calc xacc w i r = w.G * (w.Mb i r + w.Md i r) * (r ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ w.G * (11 / 10 * w.Mb i r) * (r ^ 2)⁻¹ := h3
        _ = w.G * (11 / 10) * (w.Mb i r * (r ^ 2)⁻¹) := by ring
  have hx0w : Tendsto (xacc w i) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hev.mono fun r h => hxpos r h.1 h.2⟩
  have hq : Tendsto (fun r => w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r))
      atTop (nhds 1) := hlim.comp hx0w
  have hlow : Tendsto (fun r => (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2
      * (a₀ * w.G * w.Mb i r)) atTop (nhds (1 ^ 2 * (a₀ * w.G * M))) :=
    (hq.pow 2).mul (hMb.const_mul (a₀ * w.G))
  have hhigh : Tendsto (fun r => (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2
      * (a₀ * w.G * (11 / 10) * w.Mb i r)) atTop
      (nhds (1 ^ 2 * (a₀ * w.G * (11 / 10) * M))) :=
    (hq.pow 2).mul (hMb.const_mul (a₀ * w.G * (11 / 10)))
  have hv4 : Tendsto (fun r => w.v i r ^ 4) atTop (nhds (V ^ 4)) := hV.pow 4
  have hineq : ∀ᶠ r in atTop,
      (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2 * (a₀ * w.G * w.Mb i r)
        ≤ w.v i r ^ 4 ∧
      w.v i r ^ 4 ≤ (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2
        * (a₀ * w.G * (11 / 10) * w.Mb i r) := by
    filter_upwards [hev] with r hrm
    obtain ⟨hr, hm⟩ := hrm
    have hid := ident w a₀ ha i r hr (hxpos r hr hm)
    have hc : 0 ≤ a₀ * w.G := (mul_pos ha w.hG).le
    have hMd := w.Md_nonneg i r
    have hd := hDM i r hr
    have h1 : a₀ * w.G * w.Mb i r ≤ a₀ * w.G * (w.Mb i r + w.Md i r) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have h2 : a₀ * w.G * (w.Mb i r + w.Md i r) ≤ a₀ * w.G * (11 / 10) * w.Mb i r := by
      calc a₀ * w.G * (w.Mb i r + w.Md i r) ≤ a₀ * w.G * (11 / 10 * w.Mb i r) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
        _ = a₀ * w.G * (11 / 10) * w.Mb i r := by ring
    rw [hid]
    exact ⟨mul_le_mul_of_nonneg_left h1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)⟩
  have hl1 : ∀ᶠ r in atTop,
      (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2 * (a₀ * w.G * w.Mb i r)
        ≤ w.v i r ^ 4 := hineq.mono fun r h => h.1
  have hl2 : ∀ᶠ r in atTop, w.v i r ^ 4 ≤
      (w.law (xacc w i r) / Real.sqrt (a₀ * xacc w i r)) ^ 2
        * (a₀ * w.G * (11 / 10) * w.Mb i r) := hineq.mono fun r h => h.2
  have hL := le_of_tendsto_of_tendsto hlow hv4 hl1
  have hU := le_of_tendsto_of_tendsto hv4 hhigh hl2
  rw [one_pow, one_mul] at hL hU
  exact ⟨hL, hU⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨a₀, ha1, _, _, _, hlim, hDM⟩ := h
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  unfold Result
  intro i j M N V U hM hN hMi hVi hMj hVj
  obtain ⟨_, u1⟩ := btf w a₀ ha hlim hDM i M V hM hMi hVi
  obtain ⟨l2, _⟩ := btf w a₀ ha hlim hDM j N U hN hMj hVj
  have e1 := mul_le_mul_of_nonneg_right u1 hN.le
  have e2 := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ 11 / 10 * M by positivity)
  linarith

def vTwo (i : ℕ) (r : ℝ) : ℝ := Real.sqrt (1 / r + ((i : ℝ) + 1))

theorem orbitTwo (i : ℕ) (r : ℝ) (hr : 0 < r) :
    vTwo i r ^ 2 / r = 1 * (1 + ((i : ℝ) + 1) * max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  unfold vTwo
  rw [Real.sq_sqrt (add_nonneg (div_nonneg zero_le_one hr.le) (by positivity)),
    max_eq_left hr.le]
  field_simp <;> ring

theorem flatTwo (i : ℕ) :
    Filter.Tendsto (vTwo i) Filter.atTop (nhds (Real.sqrt ((i : ℝ) + 1))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => 1 / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const ((i : ℝ) + 1))
  rw [zero_add] at h2
  exact h2

/-- Newtonian world in which each galaxy carries its own tuned dark halo. -/
def wTwo : World where
  G := 1
  hG := one_pos
  Mb := fun _ _ => 1
  Md := fun i r => ((i : ℝ) + 1) * max r 0
  v := vTwo
  law := id
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun i r => mul_nonneg (by positivity) (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitTwo i r hr
  flat := fun i => ⟨1, Real.sqrt ((i : ℝ) + 1), one_pos,
    Real.sqrt_pos.mpr (by positivity), tendsto_const_nhds, flatTwo i⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wTwo, fun h => ?_⟩
  unfold Result at h
  have := h 1 0 1 1 (Real.sqrt (((1 : ℕ) : ℝ) + 1)) (Real.sqrt (((0 : ℕ) : ℝ) + 1))
    one_pos one_pos tendsto_const_nhds (flatTwo 1) tendsto_const_nhds (flatTwo 0)
  have e : Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have e0 : Real.sqrt (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  rw [e0] at this
  have e4 : Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 4 = 4 := by
    rw [show Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 4
        = (Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 by ring, e]
    norm_num
  rw [e4] at this
  norm_num at this
