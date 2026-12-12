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
/-- Universal baryonic floor on rotation: a single constant `k > 0` such that in every
galaxy, at every radius, the fourth power of the rotation speed is at least
`k · G · (enclosed baryonic mass)`. -/
def Result (w : World) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ i : ℕ, ∀ r : ℝ, 0 < r → k * w.G * w.Mb i r ≤ (w.v i r) ^ 4

-- @@ Proof
theorem law_floor (L : ℝ → ℝ) (a₀ : ℝ) (ha : 0 < a₀)
    (hb : ∀ x : ℝ, 0 < x → x ≤ L x)
    (h0 : Filter.Tendsto (fun x => L x / Real.sqrt (a₀ * x))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → c * Real.sqrt (a₀ * x) ≤ L x := by
  have hev := h0.eventually (eventually_gt_nhds (show (1/2 : ℝ) < 1 by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min (1/2) (ε / (ε + a₀)), lt_min (by norm_num) (div_pos hε (by linarith)), ?_⟩
  intro x hx
  have hs0 : 0 ≤ Real.sqrt (a₀ * x) := Real.sqrt_nonneg _
  rcases lt_or_ge x ε with hxε | hxε
  · have hmem : x ∈ Metric.ball (0:ℝ) ε ∩ Set.Ioi 0 := by
      refine ⟨?_, hx⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
      exact hxε
    have h : (1/2 : ℝ) < L x / Real.sqrt (a₀ * x) := hball hmem
    have hs : 0 < Real.sqrt (a₀ * x) := Real.sqrt_pos.mpr (mul_pos ha hx)
    have h' : (1/2 : ℝ) * Real.sqrt (a₀ * x) < L x := (lt_div_iff₀ hs).mp h
    calc min (1/2) (ε / (ε + a₀)) * Real.sqrt (a₀ * x)
        ≤ (1/2) * Real.sqrt (a₀ * x) := mul_le_mul_of_nonneg_right (min_le_left _ _) hs0
      _ ≤ L x := h'.le
  · have hsq : Real.sqrt (a₀ * x) ≤ a₀ + x := by
      have h1 : Real.sqrt (a₀ * x) ≤ Real.sqrt ((a₀ + x) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_pos ha hx, sq_nonneg a₀, sq_nonneg x])
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hq : 0 ≤ ε / (ε + a₀) := div_nonneg hε.le (by linarith)
    have hlast : ε / (ε + a₀) * (a₀ + x) ≤ x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hxε ha.le]
    calc min (1/2) (ε / (ε + a₀)) * Real.sqrt (a₀ * x)
        ≤ ε / (ε + a₀) * Real.sqrt (a₀ * x) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs0
      _ ≤ ε / (ε + a₀) * (a₀ + x) := mul_le_mul_of_nonneg_left hsq hq
      _ ≤ x := hlast
      _ ≤ L x := hb x hx

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨a₀, ha1, _, hb, _, h0, _⟩ := hH
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha1
  obtain ⟨c, hc, hfl⟩ := law_floor w.law a₀ ha hb h0
  refine ⟨c ^ 2 * a₀, mul_pos (pow_pos hc 2) ha, ?_⟩
  intro i r hr
  have hr0 : r ≠ 0 := hr.ne'
  rcases (w.Mb_nonneg i r).eq_or_lt with hM | hM
  · rw [← hM, mul_zero]
    positivity
  · have hgb0 : 0 < w.G * w.Mb i r / r ^ 2 := div_pos (mul_pos w.hG hM) (pow_pos hr 2)
    have hle : w.G * w.Mb i r / r ^ 2 ≤ w.G * (w.Mb i r + w.Md i r) / r ^ 2 := by
      have e : w.G * (w.Mb i r + w.Md i r) / r ^ 2
          = w.G * w.Mb i r / r ^ 2 + w.G * w.Md i r / r ^ 2 := by ring
      have : 0 ≤ w.G * w.Md i r / r ^ 2 :=
        div_nonneg (mul_nonneg w.hG.le (w.Md_nonneg i r)) (sq_nonneg r)
      linarith
    have hv2 : w.v i r ^ 2 = w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) * r :=
      (div_eq_iff hr0).mp (w.orbit i r hr)
    have hL : c * Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2))
        ≤ w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) :=
      (hfl _ hgb0).trans (w.law_mono hle)
    have h1 : c * Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) * r ≤ w.v i r ^ 2 := by
      rw [hv2]
      exact mul_le_mul_of_nonneg_right hL hr.le
    have h0' : 0 ≤ c * Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) * r :=
      mul_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg _)) hr.le
    have h2 := mul_self_le_mul_self h0' h1
    have hs2 : Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) ^ 2
        = a₀ * (w.G * w.Mb i r / r ^ 2) := Real.sq_sqrt (mul_pos ha hgb0).le
    have hcancel : w.G * w.Mb i r / r ^ 2 * r ^ 2 = w.G * w.Mb i r := by
      field_simp
    calc c ^ 2 * a₀ * w.G * w.Mb i r
        = c ^ 2 * a₀ * (w.G * w.Mb i r / r ^ 2 * r ^ 2) := by rw [hcancel]; ring
      _ = c ^ 2 * (Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) ^ 2) * r ^ 2 := by
          rw [hs2]; ring
      _ = (c * Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) * r)
          * (c * Real.sqrt (a₀ * (w.G * w.Mb i r / r ^ 2)) * r) := by ring
      _ ≤ w.v i r ^ 2 * w.v i r ^ 2 := h2
      _ = w.v i r ^ 4 := by ring

theorem orbitBig (n : ℕ) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (Gw * ((n:ℝ) + 1) / r + Gw) ^ 2 / r
      = Gw * (((n:ℝ) + 1) + max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  have hn : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
  rw [Real.sq_sqrt (add_nonneg (div_nonneg (mul_nonneg Gw_pos.le hn) hr.le) Gw_pos.le),
    max_eq_left hr.le]
  field_simp <;> ring

theorem flatBig (n : ℕ) : Filter.Tendsto
    (fun r : ℝ => Real.sqrt (Gw * ((n:ℝ) + 1) / r + Gw))
    Filter.atTop (nhds (Real.sqrt Gw)) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw * ((n:ℝ) + 1) / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.add_const Gw)
  rw [zero_add] at h2
  exact h2

/-- Newtonian world with fixed halos and ever more massive baryonic components. -/
def wBig : World where
  G := Gw
  hG := Gw_pos
  Mb := fun i _ => (i:ℝ) + 1
  Md := fun _ r => max r 0
  v := fun i r => Real.sqrt (Gw * ((i:ℝ) + 1) / r + Gw)
  law := id
  Mb_nonneg := fun i _ => add_nonneg (Nat.cast_nonneg i) zero_le_one
  Md_nonneg := fun _ r => le_max_right r 0
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitBig i r hr
  flat := fun i => ⟨(i:ℝ) + 1, Real.sqrt Gw, by positivity, Real.sqrt_pos.mpr Gw_pos,
    tendsto_const_nhds, flatBig i⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wBig, ?_⟩
  rintro ⟨k, hk, hall⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Gw / k)
  have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h := hall n ((n:ℝ) + 1) hpos
  change k * Gw * ((n:ℝ) + 1)
    ≤ Real.sqrt (Gw * ((n:ℝ) + 1) / ((n:ℝ) + 1) + Gw) ^ 4 at h
  have e1 : Gw * ((n:ℝ) + 1) / ((n:ℝ) + 1) + Gw = 2 * Gw := by
    rw [mul_div_assoc, div_self hpos.ne', mul_one]; ring
  have e2 : Real.sqrt (2 * Gw) ^ 4 = (2 * Gw) ^ 2 := by
    rw [show Real.sqrt (2 * Gw) ^ 4 = (Real.sqrt (2 * Gw) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_pos two_pos Gw_pos).le]
  rw [e1, e2] at h
  have h4 : 4 * Gw < n * k := (div_lt_iff₀ hk).mp hn
  have h5 : 4 * Gw * Gw < n * k * Gw := mul_lt_mul_of_pos_right h4 Gw_pos
  nlinarith [mul_pos hk Gw_pos]
