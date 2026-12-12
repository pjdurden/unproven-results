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
/-- Finite dark halos: in every galaxy the enclosed dark mass `Md i r` converges
to a finite limit as `r → ∞`. No galaxy carries a dark halo whose mass keeps
growing with radius. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)

-- @@ Proof
def encM (w : World) (i : ℕ) (r : ℝ) : ℝ := w.Mb i r + w.Md i r

def gN (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * encM w i r / r ^ 2

theorem encM_nonneg (w : World) (i : ℕ) (r : ℝ) : 0 ≤ encM w i r :=
  add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r)

theorem gN_nonneg (w : World) (i : ℕ) (r : ℝ) : 0 ≤ gN w i r :=
  div_nonneg (mul_nonneg w.hG.le (encM_nonneg w i r)) (sq_nonneg r)

theorem orbit' (w : World) (i : ℕ) (r : ℝ) (hr : 0 < r) :
    w.v i r ^ 2 / r = w.law (gN w i r) :=
  w.orbit i r hr

theorem gN_le (w : World) (hge : ∀ x : ℝ, 0 < x → x ≤ w.law x) (i : ℕ) (r : ℝ)
    (hr : 0 < r) : gN w i r ≤ w.v i r ^ 2 / r := by
  rw [orbit' w i r hr]
  rcases eq_or_lt_of_le (gN_nonneg w i r) with h | h
  · rw [← h, w.law_zero]
  · exact hge _ h

theorem acc_tendsto (w : World) (i : ℕ) (V : ℝ)
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    Filter.Tendsto (fun r => w.v i r ^ 2 / r) Filter.atTop (nhds 0) :=
  (hv.pow 2).div_atTop Filter.tendsto_id

theorem gN_tendsto (w : World) (hge : ∀ x : ℝ, 0 < x → x ≤ w.law x) (i : ℕ) (M V : ℝ)
    (hM : 0 < M) (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hv : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    Filter.Tendsto (gN w i) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  have h0 : Filter.Tendsto (gN w i) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (acc_tendsto w i V hv)
      (Filter.Eventually.of_forall (gN_nonneg w i))
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono (fun r hr => gN_le w hge i r hr))
  have hpos : ∀ᶠ r in Filter.atTop, gN w i r ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hMb.eventually (Ioi_mem_nhds hM)]
      with r hr hb
    have hb' : 0 < w.Mb i r := hb
    have he : 0 < encM w i r := add_pos_of_pos_of_nonneg hb' (w.Md_nonneg i r)
    show 0 < w.G * encM w i r / r ^ 2
    exact div_pos (mul_pos w.hG he) (pow_pos hr 2)
  exact tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩

theorem sqrt_scale (a G m r : ℝ) (hr : 0 < r) :
    r * Real.sqrt (a * (G * m / r ^ 2)) = Real.sqrt (a * G * m) := by
  have e : a * (G * m / r ^ 2) = (a * G * m) / r ^ 2 := by ring
  have hr' : r ≠ 0 := hr.ne'
  rw [e, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  first | (field_simp; done) | (field_simp; ring)

theorem alg (u t s : ℝ) (hu : u ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0) :
    u / (u / t / s) = t * s := by
  first | (field_simp; done) | (field_simp; ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH i
  obtain ⟨a, ha1, _, hge, _, hlim0, _⟩ := hH
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  obtain ⟨M, V, hM, hV, hMb, hv⟩ := w.flat i
  have hg := gN_tendsto w hge i M V hM hMb hv
  have hq := hlim0.comp hg
  have hdiv := (hv.pow 2).div hq one_ne_zero
  rw [div_one] at hdiv
  have heq : ∀ᶠ r in Filter.atTop,
      w.v i r ^ 2 / ((fun x => w.law x / Real.sqrt (a * x)) ∘ gN w i) r
        = Real.sqrt (a * w.G * encM w i r) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), (tendsto_nhdsWithin_iff.mp hg).2,
      hv.eventually (Ioi_mem_nhds hV)] with r hr hgr hvr
    have hg' : 0 < gN w i r := hgr
    have hv' : 0 < w.v i r := hvr
    have hs : 0 < Real.sqrt (a * gN w i r) := Real.sqrt_pos.mpr (mul_pos ha hg')
    have hsc : r * Real.sqrt (a * gN w i r) = Real.sqrt (a * w.G * encM w i r) :=
      sqrt_scale a w.G (encM w i r) r hr
    show w.v i r ^ 2 / (w.law (gN w i r) / Real.sqrt (a * gN w i r)) = _
    rw [← orbit' w i r hr, ← hsc]
    exact alg _ _ _ (pow_ne_zero 2 hv'.ne') hr.ne' hs.ne'
  have hsq : Filter.Tendsto (fun r => Real.sqrt (a * w.G * encM w i r)) Filter.atTop
      (nhds (V ^ 2)) :=
    hdiv.congr' heq
  have hsq2 : Filter.Tendsto (fun r => a * w.G * encM w i r) Filter.atTop
      (nhds ((V ^ 2) ^ 2)) := by
    have e : ∀ r, Real.sqrt (a * w.G * encM w i r) ^ 2 = a * w.G * encM w i r := fun r =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg ha.le w.hG.le) (encM_nonneg w i r))
    exact (hsq.pow 2).congr e
  have haG : a * w.G ≠ 0 := (mul_pos ha w.hG).ne'
  have hE : Filter.Tendsto (encM w i) Filter.atTop
      (nhds ((a * w.G)⁻¹ * (V ^ 2) ^ 2)) := by
    have e : ∀ r, (a * w.G)⁻¹ * (a * w.G * encM w i r) = encM w i r := fun r => by
      first
        | (rw [← mul_assoc, inv_mul_cancel₀ haG, one_mul]; done)
        | (field_simp; done)
    exact (hsq2.const_mul (a * w.G)⁻¹).congr e
  refine ⟨(a * w.G)⁻¹ * (V ^ 2) ^ 2 - M, ?_⟩
  have e : ∀ r, encM w i r - w.Mb i r = w.Md i r := fun r => by
    unfold encM
    ring
  exact (hE.sub hMb).congr e

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  obtain ⟨D, hD⟩ := h 0
  have h1 : ∀ᶠ r in Filter.atTop, wNewt.Md 0 r ∈ Set.Iio (D + 1) :=
    hD.eventually (Iio_mem_nhds (lt_add_one D))
  obtain ⟨r, hr1, hr2⟩ := (h1.and (Filter.eventually_gt_atTop (D + 1))).exists
  have hr1' : max r 0 < D + 1 := hr1
  have := le_max_left r 0
  linarith
