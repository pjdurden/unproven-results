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
/-- The dark mass that a Newtonian observer infers inside radius `r` of galaxy `i`:
the mass `r v² / G` required by the rotation speed, minus the baryonic mass. -/
def apparentDark (w : World) (i : ℕ) (r : ℝ) : ℝ :=
  r * (w.v i r) ^ 2 / w.G - w.Mb i r

/-- Let galaxy `k` have the same total baryonic mass as a finite collection `S` of galaxies
together, each of which holds at most a fraction `s` of that total. Then at all large radii
the apparent dark mass of `k` is positive, is below `1.1 √s` times the summed apparent dark
mass of the collection, and is above `0.9 / √N` times that sum, with `N` the size of `S`. -/
def Result (w : World) : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ) (m : ℕ → ℝ) (s : ℝ),
    (∀ i, Filter.Tendsto (w.Mb i) Filter.atTop (nhds (m i))) →
    m k = ∑ i ∈ S, m i →
    (∀ i ∈ S, m i ≤ s * m k) →
    ∀ᶠ r : ℝ in Filter.atTop,
      0 < apparentDark w k r ∧
      apparentDark w k r < 11 / 10 * Real.sqrt s * ∑ i ∈ S, apparentDark w i r ∧
      9 / 10 * ∑ i ∈ S, apparentDark w i r
        < Real.sqrt (S.card : ℝ) * apparentDark w k r

-- @@ Proof
theorem keyAlg (a g m r u L : ℝ) (ha : 0 < a) (hg : 0 < g) (hm : 0 < m) (hr : 0 < r)
    (hL : u / r = L) :
    (L / Real.sqrt (a * (g * m / r ^ 2))) ^ 2 * (a * g * m) = u ^ 2 := by
  subst hL
  have hnn : 0 ≤ a * (g * m / r ^ 2) :=
    (mul_pos ha (div_pos (mul_pos hg hm) (pow_pos hr 2))).le
  have hne : a * g * m ≠ 0 := (mul_pos (mul_pos ha hg) hm).ne'
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  have e2 : a * (g * m / r ^ 2) = (a * g * m) / r ^ 2 := by ring
  rw [div_pow, Real.sq_sqrt hnn, e2, div_pow]
  rw [div_div_div_cancel_right₀ hr2, div_mul_cancel₀ _ hne]

/-- Finite sums of convergent functions converge to the sum of the limits. -/
theorem sumTendsto (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (h : ∀ i, Filter.Tendsto (f i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun r : ℝ => ∑ i ∈ S, f i r) Filter.atTop
      (nhds (∑ i ∈ S, c i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Flat speeds are fixed by baryonic mass, up to the ten percent dark-mass allowance. -/
theorem btfr (w : World) (a : ℝ) (ha : 0 < a)
    (hlim : Filter.Tendsto (fun x => w.law x / Real.sqrt (a * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hD : ∀ i r, 0 < r → w.Md i r ≤ w.Mb i r / 10)
    (i : ℕ) (M V : ℝ) (hM : 0 < M)
    (hMt : Filter.Tendsto (w.Mb i) Filter.atTop (nhds M))
    (hVt : Filter.Tendsto (w.v i) Filter.atTop (nhds V)) :
    a * w.G * M ≤ (V ^ 2) ^ 2 ∧ (V ^ 2) ^ 2 ≤ 11 / 10 * (a * w.G * M) := by
  have hG := w.hG
  have haG : 0 < a * w.G := mul_pos ha hG
  have hpos : ∀ᶠ r in Filter.atTop, 0 < w.Mb i r := (tendsto_order.1 hMt).1 0 hM
  have hu : Filter.Tendsto (fun r : ℝ => w.G * ((11 / 10 : ℝ) * w.Mb i r) / r ^ 2)
      Filter.atTop (nhds 0) :=
    ((hMt.const_mul (11 / 10 : ℝ)).const_mul w.G).div_atTop
      (Filter.tendsto_pow_atTop two_ne_zero)
  have hx0 : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      exact div_nonneg (mul_nonneg hG.le
        (add_nonneg (w.Mb_nonneg i r) (w.Md_nonneg i r))) (sq_nonneg r)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have h1 := hD i r hr
      have h2 : w.Mb i r + w.Md i r ≤ (11 / 10 : ℝ) * w.Mb i r := by linarith
      have h3 : w.G * (w.Mb i r + w.Md i r) ≤ w.G * ((11 / 10 : ℝ) * w.Mb i r) :=
        mul_le_mul_of_nonneg_left h2 hG.le
      exact div_le_div_of_nonneg_right h3 (sq_nonneg r)
  have hx : Filter.Tendsto (fun r : ℝ => w.G * (w.Mb i r + w.Md i r) / r ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx0, ?_⟩
    filter_upwards [hpos, Filter.eventually_gt_atTop (0 : ℝ)] with r hm hr
    exact Set.mem_Ioi.mpr (div_pos (mul_pos hG
      (add_pos_of_pos_of_nonneg hm (w.Md_nonneg i r))) (pow_pos hr 2))
  obtain ⟨q, hq, hkey⟩ : ∃ q : ℝ → ℝ, Filter.Tendsto q Filter.atTop (nhds 1) ∧
      ∀ᶠ r in Filter.atTop,
        (q r) ^ 2 * (a * w.G * (w.Mb i r + w.Md i r)) = ((w.v i r) ^ 2) ^ 2 := by
    refine ⟨fun r => w.law (w.G * (w.Mb i r + w.Md i r) / r ^ 2) /
      Real.sqrt (a * (w.G * (w.Mb i r + w.Md i r) / r ^ 2)), hlim.comp hx, ?_⟩
    filter_upwards [hpos, Filter.eventually_gt_atTop (0 : ℝ)] with r hm hr
    exact keyAlg a w.G (w.Mb i r + w.Md i r) r ((w.v i r) ^ 2) _ ha hG
      (add_pos_of_pos_of_nonneg hm (w.Md_nonneg i r)) hr (w.orbit i r hr)
  have hv4 : Filter.Tendsto (fun r => ((w.v i r) ^ 2) ^ 2) Filter.atTop
      (nhds ((V ^ 2) ^ 2)) := (hVt.pow 2).pow 2
  constructor
  · have hle : ∀ᶠ r in Filter.atTop,
        (q r) ^ 2 * (a * w.G * w.Mb i r) ≤ ((w.v i r) ^ 2) ^ 2 := by
      filter_upwards [hkey] with r hk
      rw [← hk]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith [w.Md_nonneg i r]) haG.le) (sq_nonneg _)
    have h1 := le_of_tendsto_of_tendsto
      ((hq.pow 2).mul (hMt.const_mul (a * w.G))) hv4 hle
    linarith
  · have hle : ∀ᶠ r in Filter.atTop,
        ((w.v i r) ^ 2) ^ 2 ≤ (q r) ^ 2 * (a * w.G * ((11 / 10 : ℝ) * w.Mb i r)) := by
      filter_upwards [hkey, Filter.eventually_gt_atTop (0 : ℝ)] with r hk hr
      have h1 := hD i r hr
      rw [← hk]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) haG.le) (sq_nonneg _)
    have h1 := le_of_tendsto_of_tendsto hv4
      ((hq.pow 2).mul ((hMt.const_mul (11 / 10 : ℝ)).const_mul (a * w.G))) hle
    linarith

/-- The two-sided comparison between one large galaxy and its pieces. -/
theorem mergeBounds (S : Finset ℕ) (k : ℕ) (m W : ℕ → ℝ) (K s : ℝ) (hK : 0 < K)
    (hm : ∀ i, 0 < m i) (hW : ∀ i, 0 < W i)
    (lo : ∀ i, K * m i ≤ (W i) ^ 2) (hi : ∀ i, (W i) ^ 2 ≤ 11 / 10 * (K * m i))
    (hsum : m k = ∑ i ∈ S, m i) (hs : ∀ i ∈ S, m i ≤ s * m k) :
    W k < 11 / 10 * Real.sqrt s * ∑ i ∈ S, W i ∧
    9 / 10 * ∑ i ∈ S, W i < Real.sqrt (S.card : ℝ) * W k := by
  have hKm : 0 < K * m k := mul_pos hK (hm k)
  constructor
  · obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.sqrt (K * m k) := ⟨_, rfl⟩
    have ht : 0 < t := by rw [htdef]; exact Real.sqrt_pos.mpr hKm
    have ht2 : t * t = K * m k := by rw [htdef]; exact Real.mul_self_sqrt hKm.le
    have hroot : Real.sqrt s * t = Real.sqrt (s * (K * m k)) := by
      rw [htdef]; exact (Real.sqrt_mul' s hKm.le).symm
    have each : ∀ i ∈ S, K * m i ≤ Real.sqrt s * t * W i := by
      intro i hiS
      have hy : Real.sqrt (K * m i) ≤ W i := Real.sqrt_le_iff.mpr ⟨(hW i).le, lo i⟩
      have hle : K * m i ≤ s * (K * m k) := by
        have h0 := mul_le_mul_of_nonneg_left (hs i hiS) hK.le
        calc K * m i ≤ K * (s * m k) := h0
          _ = s * (K * m k) := by ring
      have hz : Real.sqrt (K * m i) ≤ Real.sqrt (s * (K * m k)) := Real.sqrt_le_sqrt hle
      rw [hroot]
      calc K * m i = Real.sqrt (K * m i) * Real.sqrt (K * m i) :=
            (Real.mul_self_sqrt (mul_pos hK (hm i)).le).symm
        _ ≤ Real.sqrt (s * (K * m k)) * W i :=
            mul_le_mul hz hy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have tot : K * m k ≤ Real.sqrt s * t * ∑ i ∈ S, W i := by
      calc K * m k = ∑ i ∈ S, K * m i := by rw [hsum, Finset.mul_sum]
        _ ≤ ∑ i ∈ S, Real.sqrt s * t * W i := Finset.sum_le_sum each
        _ = Real.sqrt s * t * ∑ i ∈ S, W i := (Finset.mul_sum _ _ _).symm
    have h5 : t ≤ Real.sqrt s * ∑ i ∈ S, W i := by
      have h6 : t * t ≤ t * (Real.sqrt s * ∑ i ∈ S, W i) := by
        calc t * t = K * m k := ht2
          _ ≤ Real.sqrt s * t * ∑ i ∈ S, W i := tot
          _ = t * (Real.sqrt s * ∑ i ∈ S, W i) := by ring
      exact le_of_mul_le_mul_left h6 ht
    have h7 : W k < 11 / 10 * t := by
      by_contra hc
      have hc' : 11 / 10 * t ≤ W k := not_lt.mp hc
      have h8 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 11 / 10 * t) hc'
      have h9 := hi k
      have h10 := mul_pos ht ht
      nlinarith [h8, h9, h10, ht2]
    calc W k < 11 / 10 * t := h7
      _ ≤ 11 / 10 * (Real.sqrt s * ∑ i ∈ S, W i) :=
          mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = 11 / 10 * Real.sqrt s * ∑ i ∈ S, W i := by ring
  · have hne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with h | h
      · exfalso
        rw [h, Finset.sum_empty] at hsum
        have := hm k
        linarith
      · exact h
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have cs : (∑ i ∈ S, W i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (W i) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have sumsq : ∑ i ∈ S, (W i) ^ 2 ≤ 11 / 10 * (K * m k) := by
      calc ∑ i ∈ S, (W i) ^ 2 ≤ ∑ i ∈ S, 11 / 10 * (K * m i) :=
            Finset.sum_le_sum (fun i _ => hi i)
        _ = 11 / 10 * (K * m k) := by rw [hsum, Finset.mul_sum, Finset.mul_sum]
    have hQ : ∑ i ∈ S, (W i) ^ 2 ≤ 11 / 10 * (W k) ^ 2 := by
      have := lo k
      linarith
    have hB := mul_le_mul_of_nonneg_left hQ hN.le
    have hC : 0 < (S.card : ℝ) * (W k) ^ 2 := mul_pos hN (pow_pos (hW k) 2)
    by_contra hc
    have hc' : Real.sqrt (S.card : ℝ) * W k ≤ 9 / 10 * ∑ i ∈ S, W i := not_lt.mp hc
    have hA := mul_self_le_mul_self
      (mul_nonneg (Real.sqrt_nonneg (S.card : ℝ)) (hW k).le) hc'
    have e : (Real.sqrt (S.card : ℝ) * W k) * (Real.sqrt (S.card : ℝ) * W k)
        = (S.card : ℝ) * (W k) ^ 2 := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hN.le]
      ring
    rw [e] at hA
    nlinarith [hA, hB, hC, cs]

/-- Squared speed left over after removing the Newtonian pull of the baryons. -/
def excess (w : World) (i : ℕ) (r : ℝ) : ℝ :=
  (w.v i r) ^ 2 - w.G * w.Mb i r / r

theorem darkAlg (g u m r : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    r / g * (u - g * m / r) = r * u / g - m := by
  field_simp

theorem scaleLt (c x y A B : ℝ) (hc : 0 < c) (h : x * A < y * B) :
    x * (c * A) < y * (c * B) := by
  have h1 := mul_lt_mul_of_pos_left h hc
  calc x * (c * A) = c * (x * A) := by ring
    _ < c * (y * B) := h1
    _ = y * (c * B) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨a, ha1, _, _, _, hlim, hD⟩ := h
  unfold Result
  intro S k m s hm hsum hs
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have hG := w.hG
  choose M V hM hV hMt hVt using w.flat
  have hmM : ∀ i, M i = m i := fun i => tendsto_nhds_unique (hMt i) (hm i)
  have hmpos : ∀ i, 0 < m i := by
    intro i
    rw [← hmM i]
    exact hM i
  have hb : ∀ i, a * w.G * m i ≤ ((V i) ^ 2) ^ 2 ∧
      ((V i) ^ 2) ^ 2 ≤ 11 / 10 * (a * w.G * m i) :=
    fun i => btfr w a ha hlim hD i (m i) (V i) (hmpos i) (hm i) (hVt i)
  have hmb : (V k) ^ 2 < 11 / 10 * Real.sqrt s * ∑ i ∈ S, (V i) ^ 2 ∧
      9 / 10 * ∑ i ∈ S, (V i) ^ 2 < Real.sqrt (S.card : ℝ) * (V k) ^ 2 :=
    mergeBounds S k m (fun i => (V i) ^ 2) (a * w.G) s (mul_pos ha hG) hmpos
      (fun i => pow_pos (hV i) 2) (fun i => (hb i).1) (fun i => (hb i).2) hsum hs
  obtain ⟨h1, h2⟩ := hmb
  have hF : ∀ i, Filter.Tendsto (fun r => excess w i r) Filter.atTop
      (nhds ((V i) ^ 2)) := by
    intro i
    have h3 := ((hVt i).pow 2).sub
      (((hm i).const_mul w.G).div_atTop Filter.tendsto_id)
    rw [sub_zero] at h3
    exact h3
  have hHF : ∀ i r, 0 < r → r / w.G * excess w i r = apparentDark w i r :=
    fun i r hr => darkAlg w.G ((w.v i r) ^ 2) (w.Mb i r) r hG.ne' hr.ne'
  have hS : Filter.Tendsto (fun r => ∑ i ∈ S, excess w i r) Filter.atTop
      (nhds (∑ i ∈ S, (V i) ^ 2)) :=
    sumTendsto S (fun i r => excess w i r) (fun i => (V i) ^ 2) hF
  have E0 : ∀ᶠ r in Filter.atTop, 0 < excess w k r :=
    (tendsto_order.1 (hF k)).1 0 (pow_pos (hV k) 2)
  have E1 : ∀ᶠ r in Filter.atTop,
      excess w k r < 11 / 10 * Real.sqrt s * ∑ i ∈ S, excess w i r :=
    (hF k).eventually_lt (hS.const_mul (11 / 10 * Real.sqrt s)) h1
  have E2 : ∀ᶠ r in Filter.atTop,
      9 / 10 * ∑ i ∈ S, excess w i r < Real.sqrt (S.card : ℝ) * excess w k r :=
    (hS.const_mul (9 / 10 : ℝ)).eventually_lt
      ((hF k).const_mul (Real.sqrt (S.card : ℝ))) h2
  filter_upwards [E0, E1, E2, Filter.eventually_gt_atTop (0 : ℝ)] with r e0 e1 e2 hr
  have hc : 0 < r / w.G := div_pos hr hG
  have hsumH : ∑ i ∈ S, apparentDark w i r = r / w.G * ∑ i ∈ S, excess w i r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (hHF i r hr).symm)
  rw [hsumH, ← hHF k r hr]
  refine ⟨mul_pos hc e0, ?_, ?_⟩
  · have e1' : 1 * excess w k r < 11 / 10 * Real.sqrt s * ∑ i ∈ S, excess w i r := by
      rw [one_mul]
      exact e1
    have h4 := scaleLt (r / w.G) 1 (11 / 10 * Real.sqrt s) _ _ hc e1'
    rw [one_mul] at h4
    exact h4
  · exact scaleLt (r / w.G) (9 / 10) (Real.sqrt (S.card : ℝ)) _ _ hc e2

/-- Baryonic masses in the Newtonian comparison world: galaxy 4 weighs four units. -/
def cR (i : ℕ) : ℝ := if i = 4 then 4 else 1

theorem cR_four : cR 4 = 4 := by simp [cR]

theorem cR_ne (i : ℕ) (h : i ≠ 4) : cR i = 1 := by simp [cR, h]

theorem cR_pos (i : ℕ) : 0 < cR i := by
  by_cases h : i = 4
  · rw [h, cR_four]; norm_num
  · rw [cR_ne i h]; norm_num

theorem cR_arg (i : ℕ) (r : ℝ) (hr : 0 < r) : 0 ≤ cR i * (Gw / r + Gw) :=
  mul_nonneg (cR_pos i).le (add_nonneg (div_nonneg Gw_pos.le hr.le) Gw_pos.le)

theorem orbitR (i : ℕ) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (cR i * (Gw / r + Gw)) ^ 2 / r
      = Gw * (cR i + cR i * max r 0) / r ^ 2 := by
  have hr' : r ≠ 0 := hr.ne'
  have h1 : Gw / r * r = Gw := div_mul_cancel₀ Gw hr'
  rw [Real.sq_sqrt (cR_arg i r hr), max_eq_left hr.le,
    div_eq_div_iff hr' (pow_ne_zero 2 hr')]
  linear_combination cR i * r * h1

theorem flatR (i : ℕ) : Filter.Tendsto (fun r : ℝ => Real.sqrt (cR i * (Gw / r + Gw)))
    Filter.atTop (nhds (Real.sqrt (cR i * Gw))) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Gw / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := (Real.continuous_sqrt.tendsto _).comp ((h1.add_const Gw).const_mul (cR i))
  rw [zero_add] at h2
  exact h2

/-- Newtonian world whose real dark halos are proportional to baryonic mass. -/
def wReal : World where
  G := Gw
  hG := Gw_pos
  Mb := fun i _ => cR i
  Md := fun i r => cR i * max r 0
  v := fun i r => Real.sqrt (cR i * (Gw / r + Gw))
  law := id
  Mb_nonneg := fun i _ => (cR_pos i).le
  Md_nonneg := fun i r => mul_nonneg (cR_pos i).le (le_max_right r 0)
  v_nonneg := fun _ _ => Real.sqrt_nonneg _
  law_zero := rfl
  law_mono := monotone_id
  orbit := fun i r hr => orbitR i r hr
  flat := fun i => ⟨cR i, Real.sqrt (cR i * Gw), cR_pos i,
    Real.sqrt_pos.mpr (mul_pos (cR_pos i) Gw_pos), tendsto_const_nhds, flatR i⟩

theorem darkReal (i : ℕ) (r : ℝ) (hr : 0 < r) : apparentDark wReal i r = cR i * r := by
  show r * Real.sqrt (cR i * (Gw / r + Gw)) ^ 2 / Gw - cR i = cR i * r
  have h1 : Gw / r * r = Gw := div_mul_cancel₀ Gw hr.ne'
  have h2 : r * (cR i * (Gw / r + Gw)) / Gw = cR i + cR i * r := by
    rw [div_eq_iff Gw_pos.ne']
    linear_combination cR i * h1
  rw [Real.sq_sqrt (cR_arg i r hr), h2]
  ring

theorem cR_sum : ∑ i ∈ Finset.range 4, cR i = 4 := by
  have h : ∑ i ∈ Finset.range 4, cR i = ∑ _i ∈ Finset.range 4, (1 : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hlt := Finset.mem_range.mp hi
    exact cR_ne i (by omega)
  rw [h]
  norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wReal, ?_⟩
  intro h
  unfold Result at h
  have hm : ∀ i, Filter.Tendsto (wReal.Mb i) Filter.atTop (nhds (cR i)) := by
    intro i
    show Filter.Tendsto (fun _ : ℝ => cR i) Filter.atTop (nhds (cR i))
    exact tendsto_const_nhds
  have hsum : cR 4 = ∑ i ∈ Finset.range 4, cR i := by rw [cR_sum, cR_four]
  have hs : ∀ i ∈ Finset.range 4, cR i ≤ (1 / 4 : ℝ) * cR 4 := by
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [cR_ne i (by omega), cR_four]
    norm_num
  have h1 := h (Finset.range 4) 4 cR (1 / 4 : ℝ) hm hsum hs
  obtain ⟨r, hr, hrpos⟩ := (h1.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have h2 := hr.2.1
  have hS : ∑ i ∈ Finset.range 4, apparentDark wReal i r = 4 * r := by
    calc ∑ i ∈ Finset.range 4, apparentDark wReal i r
        = ∑ i ∈ Finset.range 4, cR i * r :=
          Finset.sum_congr rfl (fun i _ => darkReal i r hrpos)
      _ = (∑ i ∈ Finset.range 4, cR i) * r := (Finset.sum_mul _ _ _).symm
      _ = 4 * r := by rw [cR_sum]
  have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hS, darkReal 4 r hrpos, cR_four, hq] at h2
  linarith
