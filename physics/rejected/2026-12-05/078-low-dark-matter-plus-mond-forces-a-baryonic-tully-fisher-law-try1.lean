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
/-- Baryonic Tully-Fisher law with fixed normalization: for every galaxy, the fourth power
of the asymptotic flat rotation speed lies between `1.0e-10 · G · M` and `1.65e-10 · G · M`,
where `M` is the total baryonic mass. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M

-- @@ Proof
open Filter Topology

/-- Newtonian acceleration sourced by all enclosed mass. -/
def xx (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * (w.Mb i r + w.Md i r) / r ^ 2

/-- Ratio of the true response to the deep-MOND response. -/
def qq (w : World) (a x : ℝ) : ℝ := w.law x / Real.sqrt (a * x)

theorem v4_eq (w : World) (i : ℕ) (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < xx w i r) :
    (w.v i r) ^ 4 = (qq w a (xx w i r)) ^ 2 * (a * w.G * (w.Mb i r + w.Md i r)) := by
  have horb : (w.v i r) ^ 2 / r = w.law (xx w i r) := w.orbit i r hr
  have hv2 : (w.v i r) ^ 2 = w.law (xx w i r) * r := (div_eq_iff hr.ne').mp horb
  have hapos : 0 < a * xx w i r := mul_pos ha hx
  have hs : Real.sqrt (a * xx w i r) ^ 2 = a * xx w i r := Real.sq_sqrt hapos.le
  have hsne : Real.sqrt (a * xx w i r) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
  have hL : w.law (xx w i r) = qq w a (xx w i r) * Real.sqrt (a * xx w i r) :=
    (div_eq_iff hsne).mp rfl
  have hr2 : (r ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hr.ne'
  have hX : w.G * (w.Mb i r + w.Md i r) = xx w i r * r ^ 2 := (div_eq_iff hr2).mp rfl
  calc (w.v i r) ^ 4 = ((w.v i r) ^ 2) ^ 2 := by ring
    _ = (w.law (xx w i r) * r) ^ 2 := by rw [hv2]
    _ = (qq w a (xx w i r) * Real.sqrt (a * xx w i r)) ^ 2 * r ^ 2 := by rw [hL]; ring
    _ = qq w a (xx w i r) ^ 2 * (a * xx w i r) * r ^ 2 := by
        linear_combination (qq w a (xx w i r) ^ 2 * r ^ 2) * hs
    _ = qq w a (xx w i r) ^ 2 * (a * w.G * (w.Mb i r + w.Md i r)) := by
        linear_combination (-(qq w a (xx w i r) ^ 2 * a)) * hX

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h i M V hMb hv
  unfold Hypothesis at h
  obtain ⟨a, ha1, ha2, _, _, hlim0, hDM⟩ := h
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  obtain ⟨M', _, hM', _, hMb', _⟩ := w.flat i
  have hMM : M = M' := tendsto_nhds_unique hMb hMb'
  have hM : 0 < M := by rw [hMM]; exact hM'
  have hev : ∀ᶠ r in Filter.atTop, 0 < r ∧ 0 < xx w i r := by
    filter_upwards [hMb.eventually (lt_mem_nhds (half_lt_self hM)),
      Filter.eventually_gt_atTop (0 : ℝ)] with r h1 h2
    refine ⟨h2, ?_⟩
    have h3 := w.Md_nonneg i r
    show 0 < w.G * (w.Mb i r + w.Md i r) / r ^ 2
    exact div_pos (mul_pos w.hG (by linarith)) (pow_pos h2 2)
  have hup : ∀ᶠ r in Filter.atTop,
      xx w i r ≤ w.G * (w.Mb i r + w.Mb i r) / r ^ 2 := by
    filter_upwards [hev] with r hr
    have h1 := hDM i r hr.1
    have h2 := w.Mb_nonneg i r
    have h3 : w.Mb i r + w.Md i r ≤ w.Mb i r + w.Mb i r := by linarith
    have h4 : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg r)
    show w.G * (w.Mb i r + w.Md i r) / r ^ 2 ≤ w.G * (w.Mb i r + w.Mb i r) / r ^ 2
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 w.hG.le) h4
  have hg : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Mb i r) / r ^ 2)
      Filter.atTop (nhds 0) :=
    ((hMb.add hMb).const_mul w.G).div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
  have hx0 : Filter.Tendsto (xx w i) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (hev.mono fun r hr => hr.2.le) hup
  have hxW : Filter.Tendsto (xx w i) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hev.mono fun r hr => hr.2⟩
  have hq : Filter.Tendsto (fun r => qq w a (xx w i r)) Filter.atTop (nhds 1) :=
    hlim0.comp hxW
  have hq2 : Filter.Tendsto (fun r => qq w a (xx w i r) ^ 2) Filter.atTop (nhds 1) := by
    have := hq.pow 2
    rwa [one_pow] at this
  have hv4 : Filter.Tendsto (fun r => w.v i r ^ 4) Filter.atTop (nhds (V ^ 4)) :=
    hv.pow 4
  have hE : ∀ᶠ r in Filter.atTop, 0 < r ∧
      w.v i r ^ 4 = qq w a (xx w i r) ^ 2 * (a * w.G * (w.Mb i r + w.Md i r)) :=
    hev.mono fun r hr => ⟨hr.1, v4_eq w i a r ha hr.1 hr.2⟩
  have hlow : a * w.G * M ≤ V ^ 4 := by
    have hlim := hq2.mul (hMb.const_mul (a * w.G))
    rw [one_mul] at hlim
    refine le_of_tendsto_of_tendsto hlim hv4 (hE.mono fun r hr => ?_)
    show qq w a (xx w i r) ^ 2 * (a * w.G * w.Mb i r) ≤ w.v i r ^ 4
    rw [hr.2]
    have h1 := w.Md_nonneg i r
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha w.hG).le) (sq_nonneg _)
  have hupp : V ^ 4 ≤ a * w.G * (M + M / 10) := by
    have hlim := hq2.mul ((hMb.add (hMb.div_const 10)).const_mul (a * w.G))
    rw [one_mul] at hlim
    refine le_of_tendsto_of_tendsto hv4 hlim (hE.mono fun r hr => ?_)
    show w.v i r ^ 4 ≤ qq w a (xx w i r) ^ 2 * (a * w.G * (w.Mb i r + w.Mb i r / 10))
    rw [hr.2]
    have h1 := hDM i r hr.1
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha w.hG).le) (sq_nonneg _)
  refine ⟨le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha1 w.hG.le) hM.le) hlow, ?_⟩
  have h10 : (0 : ℝ) ≤ M + M / 10 := by linarith
  calc V ^ 4 ≤ a * w.G * (M + M / 10) := hupp
    _ ≤ 1.5e-10 * w.G * (M + M / 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 w.hG.le) h10
    _ = 1.65e-10 * w.G * M := by
        rw [show (1.65e-10 : ℝ) = 1.5e-10 * (11 / 10) by norm_num]
        ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, fun h => ?_⟩
  have h1 := (h 0 1 (Real.sqrt Gw) tendsto_const_nhds flatNewt).1
  have h4 : Real.sqrt Gw ^ 4 = Gw ^ 2 := by
    have h5 := Real.sq_sqrt Gw_pos.le
    calc Real.sqrt Gw ^ 4 = (Real.sqrt Gw ^ 2) ^ 2 := by ring
      _ = Gw ^ 2 := by rw [h5]
  have h6 : (1.0e-10 : ℝ) * Gw * 1 ≤ Gw ^ 2 := by
    rw [← h4]
    exact h1
  norm_num [Gw] at h6
