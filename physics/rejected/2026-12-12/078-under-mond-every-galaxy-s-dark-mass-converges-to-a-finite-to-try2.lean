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
/-- In every galaxy the enclosed dark mass tends to a finite limit at large radius:
each galaxy has a definite, finite total dark mass. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)

-- @@ Proof
lemma alg (q S L g r v a G T : ℝ) (e1 : q * S = L) (e2 : S ^ 2 = a * g)
    (e3 : g * r ^ 2 = G * T) (e4 : v ^ 2 = L * r) :
    T * (q ^ 2 * (a * G)) = v ^ 4 := by
  linear_combination ((q * S + L) * r ^ 2) * e1 + (-q ^ 2 * r ^ 2) * e2
    + (-q ^ 2 * a) * e3 + (-(v ^ 2 + L * r)) * e4

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  unfold Result
  intro i
  obtain ⟨a, ha1, _, hge, _, hlim, hDM⟩ := h
  obtain ⟨M, V, hM, _, hMb, hv⟩ := w.flat i
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have hG : 0 < w.G := w.hG
  have hlow : ∀ᶠ r in Filter.atTop, M / 2 < w.Mb i r :=
    hMb.eventually_const_lt (half_lt_self hM)
  have hup : ∀ᶠ r in Filter.atTop, w.Mb i r < M + 1 :=
    hMb.eventually_lt_const (lt_add_one M)
  have hpos : ∀ᶠ r in Filter.atTop, (0 : ℝ) < r := Filter.eventually_gt_atTop 0
  have hgt : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
    have hup0 : Filter.Tendsto (fun r : ℝ => w.G * (2 * (M + 1)) / r ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup0 ?_ ?_
    · filter_upwards [hpos, hlow] with r hr h1
      have h0 := w.Md_nonneg i r
      have hT : 0 < w.Mb i r + w.Md i r := by linarith
      exact (div_pos (mul_pos hG hT) (pow_pos hr 2)).le
    · filter_upwards [hpos, hup] with r hr h2
      have hD := hDM i r hr
      have h0 := w.Mb_nonneg i r
      have hle : w.Mb i r + w.Md i r ≤ 2 * (M + 1) := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hG.le)
        (pow_pos hr 2).le
  have hgev : ∀ᶠ r in Filter.atTop,
      w.G * (w.Mb i r + w.Md i r) / r ^ 2 ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hpos, hlow] with r hr h1
    have h0 := w.Md_nonneg i r
    have hT : 0 < w.Mb i r + w.Md i r := by linarith
    exact div_pos (mul_pos hG hT) (pow_pos hr 2)
  have hg0 : Filter.Tendsto (fun r => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hgt, hgev⟩
  have hq := hlim.comp hg0
  have hne : (1 : ℝ) ^ 2 * (a * w.G) ≠ 0 := by
    rw [one_pow, one_mul]; exact (mul_pos ha hG).ne'
  have hdiv := (hv.pow 4).div ((hq.pow 2).mul_const (a * w.G)) hne
  have hev : ∀ᶠ r in Filter.atTop,
      w.v i r ^ 4 / ((w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2)
        / Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2))) ^ 2 * (a * w.G))
        = w.Mb i r + w.Md i r := by
    filter_upwards [hpos, hlow] with r hr h1
    have h0 := w.Md_nonneg i r
    have hTpos : 0 < w.Mb i r + w.Md i r := by linarith
    have e4' := (div_eq_iff hr.ne').mp (w.orbit i r hr)
    set T := w.Mb i r + w.Md i r with hTdef
    set g := w.G * T / r ^ 2 with hgdef
    set L := w.law g with hLdef
    set S := Real.sqrt (a * g) with hSdef
    have hgpos : 0 < g := div_pos (mul_pos hG hTpos) (pow_pos hr 2)
    have hL : 0 < L := lt_of_lt_of_le hgpos (hge g hgpos)
    have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos ha hgpos)
    have e1 : L / S * S = L := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hS.ne', mul_one]
    have e2 : S ^ 2 = a * g := Real.sq_sqrt (mul_pos ha hgpos).le
    have e3 : g * r ^ 2 = w.G * T := by
      rw [hgdef, div_mul_eq_mul_div, mul_div_assoc, div_self (pow_pos hr 2).ne', mul_one]
    have e4 : w.v i r ^ 2 = L * r := e4'
    have hden : (L / S) ^ 2 * (a * w.G) ≠ 0 :=
      (mul_pos (pow_pos (div_pos hL hS) 2) (mul_pos ha hG)).ne'
    rw [div_eq_iff hden]
    exact (alg (L / S) S L g r (w.v i r) a w.G T e1 e2 e3 e4).symm
  have hT : Filter.Tendsto (fun r => w.Mb i r + w.Md i r) Filter.atTop
      (nhds (V ^ 4 / (1 ^ 2 * (a * w.G)))) := hdiv.congr' hev
  refine ⟨V ^ 4 / (1 ^ 2 * (a * w.G)) - M, ?_⟩
  have h3 := hT.sub hMb
  refine h3.congr ?_
  intro r
  show w.Mb i r + w.Md i r - w.Mb i r = w.Md i r
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNewt, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨D, hD⟩ := h 0
  have hD' : Filter.Tendsto (fun r : ℝ => max r 0) Filter.atTop (nhds D) := hD
  have hev : ∀ᶠ r in Filter.atTop, max r 0 < D + 1 :=
    hD'.eventually_lt_const (lt_add_one D)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hev
  have h1 := hb (max b (D + 1)) (le_max_left _ _)
  have h2 : max b (D + 1) ≤ max (max b (D + 1)) 0 := le_max_left _ _
  have h3 : D + 1 ≤ max b (D + 1) := le_max_right _ _
  linarith
