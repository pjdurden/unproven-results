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
/-- Finite dark halos: in every galaxy the enclosed dark mass converges, as the radius
goes to infinity, to a finite nonnegative limit. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ Filter.Tendsto (w.Md i) Filter.atTop (nhds D)

-- @@ Proof
/-- Newtonian acceleration sourced by all enclosed mass. -/
def nacc (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * (w.Mb i r + w.Md i r) / r ^ 2

theorem orbit_nacc (w : World) (i : ℕ) (r : ℝ) (hr : 0 < r) :
    w.v i r ^ 2 / r = w.law (nacc w i r) := w.orbit i r hr

theorem ev_pos (w : World) (i : ℕ) (M : ℝ) (hM : 0 < M)
    (hMb : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M)) :
    ∀ᶠ r in Filter.atTop, 0 < r ∧ 0 < nacc w i r := by
  have h1 : ∀ᶠ r in Filter.atTop, 0 < w.Mb i r := hMb.eventually (lt_mem_nhds hM)
  filter_upwards [h1, Filter.eventually_gt_atTop (0 : ℝ)] with r hb hr
  refine ⟨hr, ?_⟩
  have hmd := w.Md_nonneg i r
  exact div_pos (mul_pos w.hG (by linarith)) (pow_pos hr 2)

theorem key (w : World) (i : ℕ) (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 < r)
    (hx : 0 < nacc w i r) (hL : nacc w i r ≤ w.law (nacc w i r)) :
    (w.v i r ^ 2 / (w.law (nacc w i r) / Real.sqrt (a * nacc w i r))) ^ 2 / (a * w.G)
      = w.Mb i r + w.Md i r := by
  have ho := orbit_nacc w i r hr
  have hpos : 0 < w.v i r ^ 2 / r := by
    rw [ho]
    linarith
  have hv2 : 0 < w.v i r ^ 2 := by
    rcases (sq_nonneg (w.v i r)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div] at hpos
      exact (lt_irrefl 0 hpos).elim
  have hv0 : w.v i r ≠ 0 := by
    intro h
    rw [h] at hv2
    norm_num at hv2
  have hv2' : w.v i r ^ 2 ≠ 0 := hv2.ne'
  have hs : 0 < Real.sqrt (a * nacc w i r) := Real.sqrt_pos.mpr (mul_pos ha hx)
  have hs' : Real.sqrt (a * nacc w i r) ≠ 0 := hs.ne'
  have hs2 : Real.sqrt (a * nacc w i r) ^ 2 = a * nacc w i r :=
    Real.sq_sqrt (mul_pos ha hx).le
  have hr' : r ≠ 0 := hr.ne'
  have ha' : a ≠ 0 := ha.ne'
  have hG' : w.G ≠ 0 := w.hG.ne'
  rw [← ho]
  have e1 : w.v i r ^ 2 / (w.v i r ^ 2 / r / Real.sqrt (a * nacc w i r))
      = Real.sqrt (a * nacc w i r) * r := by
    field_simp <;> ring
  rw [e1, mul_pow, hs2]
  unfold nacc
  field_simp <;> ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH i
  unfold Hypothesis at hH
  obtain ⟨a, ha1, _, hge, _, h0, _⟩ := hH
  have ha : 0 < a := by
    have : (0 : ℝ) < 1.0e-10 := by norm_num
    linarith
  obtain ⟨M, V, hM, _, hMb, hv⟩ := w.flat i
  have hev := ev_pos w i M hM hMb
  have hvr : Filter.Tendsto (fun r => w.v i r ^ 2 / r) Filter.atTop (nhds 0) :=
    (hv.pow 2).div_atTop Filter.tendsto_id
  have hx0 : Filter.Tendsto (nacc w i) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvr ?_ ?_
    · exact hev.mono fun r h => h.2.le
    · refine hev.mono fun r h => ?_
      show nacc w i r ≤ w.v i r ^ 2 / r
      rw [orbit_nacc w i r h.1]
      exact hge _ h.2
  have hxw : Filter.Tendsto (nacc w i) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hev.mono fun r h => h.2⟩
  have hq := h0.comp hxw
  have hlim : Filter.Tendsto
      (fun r => (w.v i r ^ 2 / (w.law (nacc w i r) / Real.sqrt (a * nacc w i r))) ^ 2
        / (a * w.G))
      Filter.atTop (nhds ((V ^ 2 / 1) ^ 2 / (a * w.G))) :=
    (((hv.pow 2).div hq one_ne_zero).pow 2).div_const (a * w.G)
  have hT : Filter.Tendsto (fun r => w.Mb i r + w.Md i r) Filter.atTop
      (nhds ((V ^ 2 / 1) ^ 2 / (a * w.G))) := by
    refine hlim.congr' ?_
    filter_upwards [hev] with r hr
    exact key w i a ha r hr.1 hr.2 (hge _ hr.2)
  have hD : Filter.Tendsto (w.Md i) Filter.atTop
      (nhds ((V ^ 2 / 1) ^ 2 / (a * w.G) - M)) := by
    have hs := hT.sub hMb
    refine hs.congr' (Filter.Eventually.of_forall fun r => ?_)
    show w.Mb i r + w.Md i r - w.Mb i r = w.Md i r
    ring
  exact ⟨_, ge_of_tendsto hD (Filter.Eventually.of_forall fun r => w.Md_nonneg i r), hD⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  obtain ⟨D, _, hD⟩ := h 0
  have h1 : ∀ᶠ r in Filter.atTop, wNewt.Md 0 r < D + 1 :=
    hD.eventually (gt_mem_nhds (show D < D + 1 by linarith))
  have h2 : ∀ᶠ r in Filter.atTop, D + 1 ≤ r := Filter.eventually_ge_atTop (D + 1)
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  change max r 0 < D + 1 at hr1
  have := le_max_left r 0
  linarith
