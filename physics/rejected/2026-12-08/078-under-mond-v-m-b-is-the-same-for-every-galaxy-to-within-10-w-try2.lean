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
/-- Universal baryonic Tully-Fisher normalization: for any two galaxies with baryonic masses
`M`, `N` and flat speeds `V`, `U`, the ratio `V⁴/M` exceeds `U⁴/N` by at most a factor 1.1.
No constant (`a₀`, `G`) appears. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (M N V U : ℝ), 0 < M → 0 < N →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds N) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds U) →
    V ^ 4 * N ≤ (11 / 10 : ℝ) * (U ^ 4 * M)

-- @@ Proof
open Filter

lemma alg (L D r K : ℝ) (hD : 0 < D) (hK : K = D * r ^ 2) :
    (L / Real.sqrt D) ^ 2 * K = r ^ 2 * L ^ 2 := by
  rw [hK, div_pow, Real.sq_sqrt hD.le]
  have h3 : L ^ 2 / D * D = L ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hD.ne', mul_one]
  linear_combination r ^ 2 * h3

lemma alg2 (A r : ℝ) (hr : 0 < r) (a c : ℝ) :
    a * (c * A) = a * (c * (A / r ^ 2)) * r ^ 2 := by
  have h2 : A / r ^ 2 * r ^ 2 = A := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (pow_ne_zero 2 hr.ne'), mul_one]
  linear_combination (-(a * c)) * h2

lemma lim_c (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hzero : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (i : ℕ) (M : ℝ) (hM0 : 0 < M) (hM : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun r => r ^ 2 * (w.law (c * (w.G * w.Mb i r / r ^ 2))) ^ 2)
      Filter.atTop (nhds (a₀ * (c * (w.G * M)))) := by
  have hpos : ∀ᶠ r in Filter.atTop, 0 < r ∧ 0 < w.Mb i r :=
    (Filter.eventually_gt_atTop 0).and (hM.eventually (lt_mem_nhds hM0))
  have h1 : Filter.Tendsto (fun r => w.G * w.Mb i r / r ^ 2) Filter.atTop (nhds 0) :=
    (hM.const_mul w.G).div_atTop (tendsto_pow_atTop two_ne_zero)
  have hX0 : Filter.Tendsto (fun r => c * (w.G * w.Mb i r / r ^ 2)) Filter.atTop (nhds 0) := by
    have h2 := h1.const_mul c
    rwa [mul_zero] at h2
  have hX : Filter.Tendsto (fun r => c * (w.G * w.Mb i r / r ^ 2)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hX0, hpos.mono fun r hr =>
      Set.mem_Ioi.mpr (mul_pos hc (div_pos (mul_pos w.hG hr.2) (pow_pos hr.1 2)))⟩
  have hf := hzero.comp hX
  have hlim := (hf.pow 2).mul (((hM.const_mul w.G).const_mul c).const_mul a₀)
  rw [one_pow, one_mul] at hlim
  refine hlim.congr' (hpos.mono fun r hr => ?_)
  have hy : 0 < a₀ * (c * (w.G * w.Mb i r / r ^ 2)) :=
    mul_pos ha (mul_pos hc (div_pos (mul_pos w.hG hr.2) (pow_pos hr.1 2)))
  exact alg (w.law (c * (w.G * w.Mb i r / r ^ 2))) (a₀ * (c * (w.G * w.Mb i r / r ^ 2))) r
    (a₀ * (c * (w.G * w.Mb i r))) hy (alg2 (w.G * w.Mb i r) r hr.1 a₀ c)

lemma btfr (w : World) (a₀ : ℝ) (ha : 0 < a₀) (hge : ∀ x : ℝ, 0 < x → x ≤ w.law x)
    (hzero : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hDM : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ) (hM0 : 0 < M) (hM : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    a₀ * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a₀ * (w.G * M)) := by
  have hpos : ∀ᶠ r in Filter.atTop, 0 < r ∧ 0 < w.Mb i r :=
    (Filter.eventually_gt_atTop 0).and (hM.eventually (lt_mem_nhds hM0))
  have hv4 := hv.pow 4
  have hlo := lim_c w a₀ ha hzero i M hM0 hM 1 one_pos
  have hhi := lim_c w a₀ ha hzero i M hM0 hM (11 / 10) (by norm_num)
  have key : ∀ r : ℝ, 0 < r → 0 < w.Mb i r →
      r ^ 2 * (w.law (1 * (w.G * w.Mb i r / r ^ 2))) ^ 2 ≤ w.v i r ^ 4 ∧
      w.v i r ^ 4 ≤ r ^ 2 * (w.law (11 / 10 * (w.G * w.Mb i r / r ^ 2))) ^ 2 := by
    intro r hr hMr
    have hT := w.orbit i r hr
    rw [div_eq_iff hr.ne'] at hT
    have hv4' : w.v i r ^ 4
        = r ^ 2 * (w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2)) ^ 2 := by
      have e : w.v i r ^ 4 = (w.v i r ^ 2) ^ 2 := by ring
      rw [e, hT]
      ring
    have hd0 := w.Md_nonneg i r
    have hdm := hDM i r hr
    have hb : 0 < 1 * (w.G * w.Mb i r / r ^ 2) := by
      rw [one_mul]
      exact div_pos (mul_pos w.hG hMr) (pow_pos hr 2)
    have e1 : w.G * (w.Mb i r + w.Md i r) / r ^ 2 - 1 * (w.G * w.Mb i r / r ^ 2)
        = w.G * w.Md i r / r ^ 2 := by ring
    have e2 : 11 / 10 * (w.G * w.Mb i r / r ^ 2) - w.G * (w.Mb i r + w.Md i r) / r ^ 2
        = w.G * (w.Mb i r / 10 - w.Md i r) / r ^ 2 := by ring
    have p1 : 0 ≤ w.G * w.Md i r / r ^ 2 :=
      div_nonneg (mul_nonneg w.hG.le hd0) (sq_nonneg r)
    have p2 : 0 ≤ w.G * (w.Mb i r / 10 - w.Md i r) / r ^ 2 :=
      div_nonneg (mul_nonneg w.hG.le (by linarith)) (sq_nonneg r)
    have m1 := w.law_mono
      (show 1 * (w.G * w.Mb i r / r ^ 2) ≤ w.G * (w.Mb i r + w.Md i r) / r ^ 2 by linarith)
    have m2 := w.law_mono
      (show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ 11 / 10 * (w.G * w.Mb i r / r ^ 2) by
        linarith)
    have l0 := hge _ hb
    have l0' : 0 ≤ w.law (1 * (w.G * w.Mb i r / r ^ 2)) := by linarith
    have l1 : 0 ≤ w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) := by linarith
    rw [hv4']
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self l0' m1) (sq_nonneg r)]
    · nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self l1 m2) (sq_nonneg r)]
  constructor
  · have h := le_of_tendsto_of_tendsto hlo hv4 (hpos.mono fun r hr => (key r hr.1 hr.2).1)
    linarith
  · have h := le_of_tendsto_of_tendsto hv4 hhi (hpos.mono fun r hr => (key r hr.1 hr.2).2)
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨a₀, ha1, _, hge, _, hzero, hDM⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  intro i j M N V U hM0 hN0 hM hv hN hu
  obtain ⟨_, hi2⟩ := btfr w a₀ ha hge hzero hDM i M V hM0 hM hv
  obtain ⟨hj1, _⟩ := btfr w a₀ ha hge hzero hDM j N U hN0 hN hu
  have h1 := mul_le_mul_of_nonneg_right hi2 hN0.le
  have h2 := mul_le_mul_of_nonneg_right hj1
    (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 11 / 10) hM0))
  nlinarith [h1, h2]

theorem orbitN2 (k : ℝ) (hk : 0 ≤ k) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw / r + Gw * k) ^ 2 / r = Gw * (1 + k * max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  rw [Real.sq_sqrt (add_nonneg (div_nonneg Gw_pos.le hr.le) (mul_nonneg Gw_pos.le hk)),
    max_eq_left hr.le]
  field_simp <;> ring

theorem flatN2 (k : ℝ) : Filter.Tendsto (fun r : ℝ => Real.sqrt (Gw / r + Gw * k))
    Filter.atTop (nhds (Real.sqrt (Gw * k))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const (Gw * k))
  rw [zero_add] at h2
  exact h2

/-- Newtonian world where each galaxy has its own linearly growing dark halo. -/
def wDM : World where
  G := Gw
  hG := Gw_pos
  Mb := fun _ _ => 1
  Md := fun i r => ((i : ℝ) + 1) * max r 0
  v := fun i r => Real.sqrt (Gw / r + Gw * ((i : ℝ) + 1))
  law := id
  Mb_nonneg := fun _ _ => zero_le_one
  Md_nonneg := fun _ r => mul_nonneg (by positivity) (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitN2 ((i : ℝ) + 1) (by positivity) r hr
  flat := fun i => ⟨1, Real.sqrt (Gw * ((i : ℝ) + 1)), one_pos,
    Real.sqrt_pos.mpr (mul_pos Gw_pos (by positivity)),
    tendsto_const_nhds, flatN2 _⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wDM, fun h => ?_⟩
  have h1 := h 1 0 1 1 _ _ one_pos one_pos tendsto_const_nhds
    (flatN2 (((1 : ℕ) : ℝ) + 1)) tendsto_const_nhds (flatN2 (((0 : ℕ) : ℝ) + 1))
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ 4 = x ^ 2 := fun x hx => by
    rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, Real.sq_sqrt hx]
  have g1 : (0 : ℝ) ≤ Gw * (((1 : ℕ) : ℝ) + 1) := mul_nonneg Gw_pos.le (by positivity)
  have g0 : (0 : ℝ) ≤ Gw * (((0 : ℕ) : ℝ) + 1) := mul_nonneg Gw_pos.le (by positivity)
  rw [e _ g1, e _ g0] at h1
  norm_num [Gw] at h1
