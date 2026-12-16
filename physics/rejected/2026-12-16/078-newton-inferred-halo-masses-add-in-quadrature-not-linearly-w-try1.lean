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
/-- The mass within radius `r` of galaxy `i` that a Newtonian astronomer infers
from the rotation speed: `v² r / G`. -/
def newtonMass (w : World) (i : ℕ) (r : ℝ) : ℝ := (w.v i r) ^ 2 * r / w.G

/-- Each galaxy has an inferred halo mass per unit radius `D i > 0`. Whenever the total
baryonic mass of galaxy `k` is the sum of those of the galaxies in `S`:
the `D`'s add in quadrature up to ten percent, and for equal progenitors the inferred
mass of `k` at large radius is below `√(6/5 / N)` times the summed inferred mass. -/
def Result (w : World) : Prop :=
  ∃ D : ℕ → ℝ,
    (∀ i, 0 < D i ∧
      Filter.Tendsto (fun r => newtonMass w i r / r) Filter.atTop (nhds (D i))) ∧
    ∀ m : ℕ → ℝ, (∀ i, Filter.Tendsto (w.Mb i) Filter.atTop (nhds (m i))) →
      ∀ (S : Finset ℕ) (k : ℕ), S.Nonempty → m k = ∑ i ∈ S, m i →
        (10 / 11 * ∑ i ∈ S, (D i) ^ 2 ≤ (D k) ^ 2 ∧
          (D k) ^ 2 ≤ 11 / 10 * ∑ i ∈ S, (D i) ^ 2) ∧
        ((∀ i ∈ S, ∀ j ∈ S, m i = m j) →
          ∀ᶠ r in Filter.atTop,
            (S.card : ℝ) * (newtonMass w k r) ^ 2
              < 6 / 5 * (∑ i ∈ S, newtonMass w i r) ^ 2)

-- @@ Proof
theorem x_tendsto (w : World) (i : ℕ) (M : ℝ)
    (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hDM : ∀ r, 0 < r → w.Md i r ≤ w.Mb i r / 10) :
    Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r => w.G * ((11 / 10 : ℝ) * w.Mb i r)) Filter.atTop
      (nhds (w.G * ((11 / 10 : ℝ) * M))) := (hMb.const_mul (11 / 10 : ℝ)).const_mul w.G
  have h2 : Filter.Tendsto (fun r => w.G * ((11 / 10 : ℝ) * w.Mb i r) / r) Filter.atTop
      (nhds 0) := h1.div_atTop Filter.tendsto_id
  have h3 : Filter.Tendsto (fun r => w.G * ((11 / 10 : ℝ) * w.Mb i r) / r / r) Filter.atTop
      (nhds 0) := h2.div_atTop Filter.tendsto_id
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (mul_nonneg w.hG.le
      (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))) (sq_nonneg r)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have h := hDM r hr
    have h' : 0 ≤ (11 / 10 : ℝ) * w.Mb i r - (w.Mb i r + w.Md i r) := by linarith
    have h4 : 0 ≤ w.G * ((11 / 10 : ℝ) * w.Mb i r - (w.Mb i r + w.Md i r)) / r ^ 2 :=
      div_nonneg (mul_nonneg w.hG.le h') (sq_nonneg r)
    have e : w.G * ((11 / 10 : ℝ) * w.Mb i r) / r / r
        - w.G * (w.Mb i r + w.Md i r) / r ^ 2
        = w.G * ((11 / 10 : ℝ) * w.Mb i r - (w.Mb i r + w.Md i r)) / r ^ 2 := by ring
    linarith

theorem alg_orbit (v q S r x a T : ℝ) (h1 : v ^ 2 = q * S * r) (h2 : S ^ 2 = a * x)
    (h3 : x * r ^ 2 = T) : v ^ 4 = q ^ 2 * (a * T) := by
  linear_combination (v ^ 2 + q * S * r) * h1 + q ^ 2 * r ^ 2 * h2 + q ^ 2 * a * h3

theorem v4_bounds (w : World) (a₀ : ℝ) (ha : 0 < a₀)
    (hdeep : Filter.Tendsto (fun x => w.law x / Real.sqrt (a₀ * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (i : ℕ) (hDM : ∀ r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (M V : ℝ) (hM : 0 < M)
    (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    a₀ * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a₀ * w.G * M) := by
  have hpos : ∀ᶠ r in Filter.atTop, 0 < w.Mb i r := hMb.eventually (lt_mem_nhds hM)
  have hx0 := x_tendsto w i M hMb hDM
  have hxpos : ∀ᶠ r in Filter.atTop,
      (w.G * (w.Mb i r + w.Md i r) / r ^ 2) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hpos, Filter.eventually_gt_atTop (0 : ℝ)] with r h1 h2
    exact div_pos (mul_pos w.hG (add_pos_of_pos_of_nonneg h1 (w.Md_nonneg i r)))
      (pow_pos h2 2)
  have hxw : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hxpos⟩
  obtain ⟨q, hq, hqe⟩ : ∃ q : ℝ → ℝ, Filter.Tendsto q Filter.atTop (nhds 1) ∧
      ∀ r, q r = w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        / Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)) :=
    ⟨_, hdeep.comp hxw, fun r => rfl⟩
  have hid : ∀ᶠ r in Filter.atTop,
      (w.v i r) ^ 4 = (q r) ^ 2 * (a₀ * (w.G * (w.Mb i r + w.Md i r))) := by
    filter_upwards [hxpos, Filter.eventually_gt_atTop (0 : ℝ)] with r hxr hr
    have hxr' : 0 < w.G * (w.Mb i r + w.Md i r) / r ^ 2 := hxr
    have horb := w.orbit i r hr
    have hs : 0 < Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos ha hxr')
    have hss := Real.sq_sqrt (mul_pos ha hxr').le
    have hl : w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        = q r * Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)) :=
      (div_eq_iff hs.ne').mp (hqe r).symm
    have hv2 : (w.v i r) ^ 2
        = q r * Real.sqrt (a₀ * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)) * r := by
      rw [← hl]
      exact (div_eq_iff hr.ne').mp horb
    have hxr2 : w.G * (w.Mb i r + w.Md i r) / r ^ 2 * r ^ 2
        = w.G * (w.Mb i r + w.Md i r) :=
      (eq_div_iff (pow_ne_zero 2 hr.ne')).mp rfl
    exact alg_orbit _ _ _ _ _ _ _ hv2 hss hxr2
  have hv4 : Filter.Tendsto (fun r => (w.v i r) ^ 4) Filter.atTop (nhds (V ^ 4)) :=
    hv.pow 4
  have hq2 : Filter.Tendsto (fun r => (q r) ^ 2) Filter.atTop (nhds 1) := by
    have h := hq.pow 2
    rw [one_pow] at h
    exact h
  have hlow : Filter.Tendsto (fun r => (q r) ^ 2 * (a₀ * (w.G * w.Mb i r))) Filter.atTop
      (nhds (1 * (a₀ * (w.G * M)))) :=
    hq2.mul ((hMb.const_mul w.G).const_mul a₀)
  have hup : Filter.Tendsto (fun r => (q r) ^ 2 * (a₀ * (w.G * ((11 / 10 : ℝ) * w.Mb i r))))
      Filter.atTop (nhds (1 * (a₀ * (w.G * ((11 / 10 : ℝ) * M))))) :=
    hq2.mul (((hMb.const_mul (11 / 10 : ℝ)).const_mul w.G).const_mul a₀)
  have hle1 : ∀ᶠ r in Filter.atTop,
      (q r) ^ 2 * (a₀ * (w.G * w.Mb i r)) ≤ (w.v i r) ^ 4 := by
    filter_upwards [hid] with r hr
    have h0 := w.Md_nonneg i r
    have h1 : w.Mb i r ≤ w.Mb i r + w.Md i r := by linarith
    rw [hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 w.hG.le) ha.le) (sq_nonneg _)
  have hle2 : ∀ᶠ r in Filter.atTop,
      (w.v i r) ^ 4 ≤ (q r) ^ 2 * (a₀ * (w.G * ((11 / 10 : ℝ) * w.Mb i r))) := by
    filter_upwards [hid, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hr0
    have h0 := hDM r hr0
    have h1 : w.Mb i r + w.Md i r ≤ (11 / 10 : ℝ) * w.Mb i r := by linarith
    rw [hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 w.hG.le) ha.le) (sq_nonneg _)
  have r1 : 1 * (a₀ * (w.G * M)) ≤ V ^ 4 := le_of_tendsto_of_tendsto hlow hv4 hle1
  have r2 : V ^ 4 ≤ 1 * (a₀ * (w.G * ((11 / 10 : ℝ) * M))) :=
    le_of_tendsto_of_tendsto hv4 hup hle2
  have e1 : 1 * (a₀ * (w.G * M)) = a₀ * w.G * M := by ring
  have e2 : 1 * (a₀ * (w.G * ((11 / 10 : ℝ) * M))) = 11 / 10 * (a₀ * w.G * M) := by ring
  rw [e1] at r1
  rw [e2] at r2
  exact ⟨r1, r2⟩

theorem alg_low (V a G M g : ℝ) (hg : G * g = 1) (h : a * G * M ≤ V ^ 4) :
    a * g * M ≤ (V ^ 2 * g) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg g)
  have e1 : g ^ 2 * (a * G * M) = a * g * M := by linear_combination (a * g * M) * hg
  have e2 : g ^ 2 * V ^ 4 = (V ^ 2 * g) ^ 2 := by ring
  rw [e1, e2] at h1
  exact h1

theorem alg_up (V a G M g : ℝ) (hg : G * g = 1) (h : V ^ 4 ≤ 11 / 10 * (a * G * M)) :
    (V ^ 2 * g) ^ 2 ≤ 11 / 10 * (a * g * M) := by
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg g)
  have e1 : g ^ 2 * (11 / 10 * (a * G * M)) = 11 / 10 * (a * g * M) := by
    linear_combination (11 / 10 * a * g * M) * hg
  have e2 : g ^ 2 * V ^ 4 = (V ^ 2 * g) ^ 2 := by ring
  rw [e1, e2] at h1
  exact h1

theorem newton_limit (w : World) (i : ℕ) (V : ℝ)
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    Filter.Tendsto (fun r => newtonMass w i r / r) Filter.atTop
      (nhds (V ^ 2 * w.G⁻¹)) := by
  have h1 : Filter.Tendsto (fun r => (w.v i r) ^ 2 * w.G⁻¹) Filter.atTop
      (nhds (V ^ 2 * w.G⁻¹)) := (hv.pow 2).mul_const _
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  show (w.v i r) ^ 2 * w.G⁻¹ = (w.v i r) ^ 2 * r / w.G / r
  rw [eq_div_iff hr.ne']
  ring

/-- A finite sum of convergent functions converges to the sum of the limits. -/
theorem sumLim (f : ℕ → ℝ → ℝ) (D : ℕ → ℝ)
    (h : ∀ i, Filter.Tendsto (f i) Filter.atTop (nhds (D i))) (S : Finset ℕ) :
    Filter.Tendsto (fun r => ∑ i ∈ S, f i r) Filter.atTop (nhds (∑ i ∈ S, D i)) := by
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem quad (D m : ℕ → ℝ) (c : ℝ)
    (h : ∀ i, c * m i ≤ (D i) ^ 2 ∧ (D i) ^ 2 ≤ 11 / 10 * (c * m i))
    (S : Finset ℕ) (k : ℕ) (hsum : m k = ∑ i ∈ S, m i) :
    10 / 11 * ∑ i ∈ S, (D i) ^ 2 ≤ (D k) ^ 2 ∧
      (D k) ^ 2 ≤ 11 / 10 * ∑ i ∈ S, (D i) ^ 2 := by
  have h1 : c * m k = ∑ i ∈ S, c * m i := by rw [hsum, Finset.mul_sum]
  have h2 : ∑ i ∈ S, c * m i ≤ ∑ i ∈ S, (D i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => (h i).1)
  have h3 : ∑ i ∈ S, (D i) ^ 2 ≤ 11 / 10 * ∑ i ∈ S, c * m i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (h i).2)
  obtain ⟨h4, h5⟩ := h k
  rw [h1] at h4 h5
  constructor
  · linarith
  · linarith

theorem equalMerge (D m : ℕ → ℝ) (c : ℝ) (hD : ∀ i, 0 < D i)
    (h : ∀ i, c * m i ≤ (D i) ^ 2 ∧ (D i) ^ 2 ≤ 11 / 10 * (c * m i))
    (S : Finset ℕ) (k : ℕ) (hS : S.Nonempty) (hsum : m k = ∑ i ∈ S, m i)
    (heq : ∀ i ∈ S, ∀ j ∈ S, m i = m j) :
    (S.card : ℝ) * (D k) ^ 2 < 6 / 5 * (∑ i ∈ S, D i) ^ 2 := by
  obtain ⟨j, hj⟩ := hS
  have hX : 0 < c * m j := by
    have h1 := pow_pos (hD j) 2
    have h2 := (h j).2
    linarith
  have hn : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
  have hmk : c * m k = (S.card : ℝ) * (c * m j) := by
    have h1 : ∑ i ∈ S, m i = ∑ _i ∈ S, m j :=
      Finset.sum_congr rfl (fun i hi => heq i hi j hj)
    rw [hsum, h1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hs : ∀ i ∈ S, Real.sqrt (c * m j) ≤ D i := by
    intro i hi
    have h1 := (h i).1
    rw [heq i hi j hj] at h1
    exact Real.sqrt_le_iff.mpr ⟨(hD i).le, h1⟩
  have hsumD : (S.card : ℝ) * Real.sqrt (c * m j) ≤ ∑ i ∈ S, D i := by
    have h1 : ∑ _i ∈ S, Real.sqrt (c * m j) ≤ ∑ i ∈ S, D i := Finset.sum_le_sum hs
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hsq : ((S.card : ℝ) * Real.sqrt (c * m j)) ^ 2 ≤ (∑ i ∈ S, D i) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hn.le (Real.sqrt_nonneg _)) hsumD 2
  have hss := Real.sq_sqrt hX.le
  have e : ((S.card : ℝ) * Real.sqrt (c * m j)) ^ 2
      = (S.card : ℝ) * ((S.card : ℝ) * (c * m j)) := by
    rw [mul_pow, hss]
    ring
  rw [e] at hsq
  have h5 := (h k).2
  rw [hmk] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hn.le
  have e6 : (S.card : ℝ) * (11 / 10 * ((S.card : ℝ) * (c * m j)))
      = 11 / 10 * ((S.card : ℝ) * ((S.card : ℝ) * (c * m j))) := by ring
  rw [e6] at h6
  have h7 : 0 < (S.card : ℝ) * ((S.card : ℝ) * (c * m j)) := mul_pos hn (mul_pos hn hX)
  linarith

theorem scaleAux (N a b r : ℝ) (hr : 0 < r) (h : N * a ^ 2 < 6 / 5 * b ^ 2) :
    N * (a * r) ^ 2 < 6 / 5 * (b * r) ^ 2 := by
  have h3 := mul_lt_mul_of_pos_right h (pow_pos hr 2)
  have e1 : N * (a * r) ^ 2 = N * a ^ 2 * r ^ 2 := by ring
  have e2 : 6 / 5 * (b * r) ^ 2 = 6 / 5 * b ^ 2 * r ^ 2 := by ring
  rw [e1, e2]
  exact h3

theorem scale (N A B r : ℝ) (hr : 0 < r) (h : N * (A / r) ^ 2 < 6 / 5 * (B / r) ^ 2) :
    N * A ^ 2 < 6 / 5 * B ^ 2 := by
  have eA : A / r * r = A := (eq_div_iff hr.ne').mp rfl
  have eB : B / r * r = B := (eq_div_iff hr.ne').mp rfl
  have h4 := scaleAux N (A / r) (B / r) r hr h
  rw [eA, eB] at h4
  exact h4

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨a₀, hlo, _, _, _, hdeep, hDM⟩ := h
  have ha : 0 < a₀ := lt_of_lt_of_le (by norm_num) hlo
  have hG := w.hG
  have hg : w.G * w.G⁻¹ = 1 := mul_inv_cancel₀ hG.ne'
  choose M V hM hV hMb hv using w.flat
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℝ, ∀ i, D i = (V i) ^ 2 * w.G⁻¹ :=
    ⟨fun i => (V i) ^ 2 * w.G⁻¹, fun _ => rfl⟩
  have hDpos : ∀ i, 0 < D i := by
    intro i
    rw [hDdef i]
    exact mul_pos (pow_pos (hV i) 2) (inv_pos.mpr hG)
  have hDlim : ∀ i, Filter.Tendsto (fun r => newtonMass w i r / r) Filter.atTop
      (nhds (D i)) := by
    intro i
    rw [hDdef i]
    exact newton_limit w i (V i) (hv i)
  have key : ∀ i, a₀ * w.G⁻¹ * M i ≤ (D i) ^ 2 ∧
      (D i) ^ 2 ≤ 11 / 10 * (a₀ * w.G⁻¹ * M i) := by
    intro i
    obtain ⟨h1, h2⟩ := v4_bounds w a₀ ha hdeep i (hDM i) (M i) (V i) (hM i) (hMb i) (hv i)
    rw [hDdef i]
    exact ⟨alg_low _ _ _ _ _ hg h1, alg_up _ _ _ _ _ hg h2⟩
  unfold Result
  refine ⟨D, fun i => ⟨hDpos i, hDlim i⟩, ?_⟩
  intro m hm S k hS hsum
  have hmM : ∀ i, m i = M i := fun i => tendsto_nhds_unique (hm i) (hMb i)
  have key' : ∀ i, a₀ * w.G⁻¹ * m i ≤ (D i) ^ 2 ∧
      (D i) ^ 2 ≤ 11 / 10 * (a₀ * w.G⁻¹ * m i) := by
    intro i
    rw [hmM i]
    exact key i
  refine ⟨quad D m (a₀ * w.G⁻¹) key' S k hsum, ?_⟩
  intro heq
  have hlt := equalMerge D m (a₀ * w.G⁻¹) hDpos key' S k hS hsum heq
  have hL : Filter.Tendsto (fun r => (S.card : ℝ) * (newtonMass w k r / r) ^ 2)
      Filter.atTop (nhds ((S.card : ℝ) * (D k) ^ 2)) :=
    ((hDlim k).pow 2).const_mul _
  have hSum : Filter.Tendsto (fun r => ∑ i ∈ S, newtonMass w i r / r)
      Filter.atTop (nhds (∑ i ∈ S, D i)) :=
    sumLim (fun i r => newtonMass w i r / r) D hDlim S
  have hR : Filter.Tendsto (fun r => (6 / 5 : ℝ) * (∑ i ∈ S, newtonMass w i r / r) ^ 2)
      Filter.atTop (nhds ((6 / 5 : ℝ) * (∑ i ∈ S, D i) ^ 2)) :=
    (hSum.pow 2).const_mul _
  filter_upwards [hL.eventually_lt hR hlt, Filter.eventually_gt_atTop (0 : ℝ)] with r h1 h2
  have h3 : (S.card : ℝ) * (newtonMass w k r / r) ^ 2
      < 6 / 5 * ((∑ i ∈ S, newtonMass w i r) / r) ^ 2 := by
    rw [Finset.sum_div]
    exact h1
  exact scale _ _ _ r h2 h3

/-- Baryonic masses 1, 2, 3, ... -/
def mu (i : ℕ) : ℝ := (i : ℝ) + 1

theorem mu_pos (i : ℕ) : 0 < mu i := by
  unfold mu
  positivity

theorem orbAlg (μ G r y : ℝ) (hr : r ≠ 0) (hy : y * r = G) :
    μ * (y + G) / r = G * (μ + μ * r) / r ^ 2 := by
  rw [div_eq_div_iff hr (pow_ne_zero 2 hr)]
  linear_combination μ * r * hy

theorem orbitLin (i : ℕ) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (mu i * (Gw / r + Gw)) ^ 2 / r
      = Gw * (mu i + mu i * max r 0) / r ^ 2 := by
  rw [Real.sq_sqrt (mul_nonneg (mu_pos i).le
    (add_nonneg (div_nonneg Gw_pos.le hr.le) Gw_pos.le)), max_eq_left hr.le]
  exact orbAlg (mu i) Gw r (Gw / r) hr.ne' ((eq_div_iff hr.ne').mp rfl)

theorem flatLin (i : ℕ) : Filter.Tendsto (fun r : ℝ => Real.sqrt (mu i * (Gw / r + Gw)))
    Filter.atTop (nhds (Real.sqrt (mu i * Gw))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp ((h1.add_const Gw).const_mul (mu i))
  rw [zero_add] at h2
  exact h2

/-- Newtonian world whose dark halos are proportional to baryonic mass. -/
def wLin : World where
  G := Gw
  hG := Gw_pos
  Mb := fun i _ => mu i
  Md := fun i r => mu i * max r 0
  v := fun i r => Real.sqrt (mu i * (Gw / r + Gw))
  law := id
  Mb_nonneg := fun i _ => (mu_pos i).le
  Md_nonneg := fun i r => mul_nonneg (mu_pos i).le (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitLin i r hr
  flat := fun i => ⟨mu i, Real.sqrt (mu i * Gw), mu_pos i,
    Real.sqrt_pos.mpr (mul_pos (mu_pos i) Gw_pos), tendsto_const_nhds, flatLin i⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wLin, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨D, hD, h⟩ := h
  have hDi : ∀ i, D i = mu i := by
    intro i
    have h1 : Filter.Tendsto (fun r => newtonMass wLin i r / r) Filter.atTop
        (nhds (Real.sqrt (mu i * Gw) ^ 2 * Gw⁻¹)) :=
      newton_limit wLin i (Real.sqrt (mu i * Gw)) (flatLin i)
    have e : Real.sqrt (mu i * Gw) ^ 2 * Gw⁻¹ = mu i := by
      rw [Real.sq_sqrt (mul_pos (mu_pos i) Gw_pos).le, mul_assoc,
        mul_inv_cancel₀ Gw_pos.ne', mul_one]
    rw [e] at h1
    exact tendsto_nhds_unique (hD i).2 h1
  have hMb : ∀ i, Filter.Tendsto (wLin.Mb i) Filter.atTop (nhds (mu i)) := fun i =>
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => mu i) Filter.atTop (nhds (mu i)))
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have hsum : mu 2 = ∑ i ∈ ({0, 1} : Finset ℕ), mu i := by
    rw [Finset.sum_pair h01]
    norm_num [mu]
  have h2 := (h mu hMb ({0, 1} : Finset ℕ) 2 ⟨0, by simp⟩ hsum).1.2
  rw [Finset.sum_pair h01, hDi 0, hDi 1, hDi 2] at h2
  norm_num [mu] at h2
