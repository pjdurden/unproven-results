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
/-- Weak-field breakdown of superposition: two collinear sources with Newtonian fields in
ratio `x : y`, scaled down together by `s → 0⁺`. The true combined acceleration divided by
the sum of the separate true accelerations tends to `√(x+y)/(√x+√y)`, which is below 1. -/
def Result (w : World) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    Filter.Tendsto (fun s : ℝ => w.law (s * (x + y)) / (w.law (s * x) + w.law (s * y)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt (x + y) / (Real.sqrt x + Real.sqrt y)))

-- @@ Proof
theorem tendsto_mul_right_F (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun s : ℝ => s * c) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Filter.Tendsto (fun s : ℝ => s * c) (nhds 0) (nhds (0 * c)) :=
      Filter.tendsto_id.mul_const c
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Set.mem_Ioi.mpr (mul_pos (Set.mem_Ioi.mp hs) hc)

theorem scaled (law : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (h : Filter.Tendsto (fun x => law x / Real.sqrt (a * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun s => law (s * c) / Real.sqrt (a * s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt c)) := by
  have h1 := (h.comp (tendsto_mul_right_F c hc)).mul_const (Real.sqrt c)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hC : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  show law (s * c) / Real.sqrt (a * (s * c)) * Real.sqrt c
    = law (s * c) / Real.sqrt (a * s)
  have e : a * (s * c) = a * s * c := by ring
  rw [e, Real.sqrt_mul (mul_pos ha hs').le c, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hC.ne']

theorem ratio_id (p q r A : ℝ) (hA : 0 < A) (hqr : 0 < q + r) :
    p / A / (q / A + r / A) = p / (q + r) := by
  have hA' : A ≠ 0 := hA.ne'
  have hq : q + r ≠ 0 := hqr.ne'
  have h1 : q / A + r / A = (q + r) / A := by ring
  rw [h1]
  field_simp <;> ring_nf

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH x y hx hy
  obtain ⟨a, ha1, _, hge, _, hlim, _⟩ := hH
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1.0e-10) ha1
  have h1 := scaled w.law a ha hlim (x + y) (add_pos hx hy)
  have h2 := scaled w.law a ha hlim x hx
  have h3 := scaled w.law a ha hlim y hy
  have hden : Real.sqrt x + Real.sqrt y ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)).ne'
  have h4 := h1.div (h2.add h3) hden
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hA : 0 < Real.sqrt (a * s) := Real.sqrt_pos.mpr (mul_pos ha hs')
  have hq : 0 < w.law (s * x) :=
    lt_of_lt_of_le (mul_pos hs' hx) (hge _ (mul_pos hs' hx))
  have hr : 0 < w.law (s * y) :=
    lt_of_lt_of_le (mul_pos hs' hy) (hge _ (mul_pos hs' hy))
  exact ratio_id (w.law (s * (x + y))) (w.law (s * x)) (w.law (s * y))
    (Real.sqrt (a * s)) hA (add_pos hq hr)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  have h1 := h 1 1 one_pos one_pos
  have h2 : Filter.Tendsto
      (fun s : ℝ => wNewt.law (s * (1 + 1)) / (wNewt.law (s * 1) + wNewt.law (s * 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    show (1 : ℝ) = s * (1 + 1) / (s * 1 + s * 1)
    rw [eq_div_iff (by linarith : (0 : ℝ) < s * 1 + s * 1).ne']
    ring
  have h3 := tendsto_nhds_unique h1 h2
  rw [Real.sqrt_one] at h3
  have h4 : Real.sqrt (1 + 1) = 1 + 1 := by
    rwa [div_eq_one_iff_eq (by norm_num : (1 : ℝ) + 1 ≠ 0)] at h3
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 1 by norm_num)
  rw [h4] at h5
  norm_num at h5
