-- @@ Hyp
/-! Lee–Wick model (Grinstein–O'Connell–Wise 2007), as a toy spectral model.

Each species `i` has an ordinary, stable, positive-norm pole of mass `m_i` (residue `+1`).
It may also have any number of extra poles. Each extra pole has a mass, a width, a residue
(its sign is the norm of the state) and a position `pos` in the complex energy plane.
The only modelling assumptions are `pos.re = mass` and `|pos.im| = width / 2`.
They do NOT fix which half-plane the pole lies in.

Causality. A response function is causal (retarded) iff it is analytic in the upper
half-plane `Im E > 0`. A pole at `E₀` with `Im E₀ > 0` gives a time-domain amplitude
`e^{-i E₀ t}` that is supported at `t < 0`, so decay products appear before their source.
Ordinary resonances sit at `M - iΓ/2`. The Lee–Wick claim is that the wrong-sign partner
sits at `M + iΓ/2`.

Finiteness. Improved power counting means the Euclidean propagator falls off faster than
`1/p²`. The claim is that the partner alone does the cancelling against its light pole.

`World` asserts none of this: no partner, no wrong sign, no acausality, no finiteness. -/

/-- A propagator pole: mass, width, residue, and complex energy-plane position. -/
structure Pole : Type where
  mass : ℝ
  width : ℝ
  residue : ℝ
  pos : ℂ

structure World : Type where
  /-- number of particle species -/
  n : ℕ
  n_pos : 0 < n
  /-- mass of the ordinary (light, stable, positive-norm) pole of each species -/
  lightMass : Fin n → ℝ
  lightMass_pos : ∀ i, 0 < lightMass i
  /-- any further poles in the full propagator of species `i` -/
  extraPoles : Fin n → List Pole
  pole_mass_pos : ∀ i, ∀ q ∈ extraPoles i, 0 < q.mass
  pole_width_nonneg : ∀ i, ∀ q ∈ extraPoles i, 0 ≤ q.width
  /-- the pole sits at energy `mass ± i·width/2` (the side is not fixed) -/
  pole_re : ∀ i, ∀ q ∈ extraPoles i, q.pos.re = q.mass
  pole_im : ∀ i, ∀ q ∈ extraPoles i, |q.pos.im| = q.width / 2

/-- Euclidean propagator of species `i` at squared momentum `p2`:
`1/(p²+m²) + Σ_q r_q/(p²+M_q²)`. -/
def propagator (w : World) (i : Fin w.n) (p2 : ℝ) : ℝ :=
  1 / (p2 + w.lightMass i ^ 2) +
    ((w.extraPoles i).map (fun q => q.residue / (p2 + q.mass ^ 2))).sum

/-- Energy-plane (near-pole) form of the same propagator:
`1/(E - m) + Σ_q r_q/(E - pos_q)`. -/
def energyPropagator (w : World) (i : Fin w.n) (E : ℂ) : ℂ :=
  1 / (E - (w.lightMass i : ℂ)) +
    ((w.extraPoles i).map (fun q => (q.residue : ℂ) / (E - q.pos))).sum

/-- `f` has a genuine singularity at `z₀`: it is unbounded on every neighbourhood of `z₀`. -/
def PoleAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∀ B ε : ℝ, 0 < ε → ∃ z : ℂ, ‖z - z₀‖ < ε ∧ B < ‖f z‖

/-- The light pole together with a single partner pole `q` (nothing else). -/
def pairProp (m : ℝ) (q : Pole) (p2 : ℝ) : ℝ :=
  1 / (p2 + m ^ 2) + q.residue / (p2 + q.mass ^ 2)

/-- The partner by itself softens the light pole: `p² · D_pair(p²) → 0`. -/
def PairUVFinite (m : ℝ) (q : Pole) : Prop :=
  Filter.Tendsto (fun p2 => p2 * pairProp m q p2) Filter.atTop (nhds 0)

/-- UV finiteness (improved power counting) of the full propagator: `p² · D(p²) → 0`. -/
def UVFinite (w : World) (i : Fin w.n) : Prop :=
  Filter.Tendsto (fun p2 => p2 * propagator w i p2) Filter.atTop (nhds 0)

/-- The Lee–Wick claim. Every species has a heavier, wrong-sign (negative-residue), unstable
partner pole. That partner sits in the upper half energy plane and the full propagator really
is singular there (microscopic acausality: effects before causes). The partner by itself
cancels the light pole's UV behaviour, and the full propagator is UV-finite. -/
def Hypothesis (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i,
    w.lightMass i < q.mass ∧ q.residue < 0 ∧ 0 < q.width ∧
    0 < q.pos.im ∧ PoleAt (energyPropagator w i) q.pos ∧
    PairUVFinite (w.lightMass i) q ∧ UVFinite w i

/-- Lee–Wick partner position `2 + i/2` (upper half-plane). -/
def lwPos : ℂ := ⟨2, 1 / 2⟩

/-- Lee–Wick partner pole: mass 2, width 1, residue -1, at `2 + i/2`. -/
def lwPole : Pole := ⟨2, 1, -1, lwPos⟩

def lwWorld : World where
  n := 1
  n_pos := Nat.one_pos
  lightMass := fun _ => 1
  lightMass_pos := fun _ => one_pos
  extraPoles := fun _ => [lwPole]
  pole_mass_pos := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [lwPole]
  pole_width_nonneg := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [lwPole]
  pole_re := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [lwPole, lwPos]
  pole_im := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [lwPole, lwPos]

theorem lw_prop (i : Fin lwWorld.n) (p2 : ℝ) :
    propagator lwWorld i p2 = 1 / (p2 + 1) + (-1) / (p2 + 4) := by
  have hm : lwWorld.lightMass i = 1 := rfl
  have he : lwWorld.extraPoles i = [lwPole] := rfl
  have hpm : lwPole.mass = 2 := rfl
  have hpr : lwPole.residue = -1 := rfl
  unfold propagator
  rw [hm, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm, hpr]
  norm_num

theorem lw_pair (i : Fin lwWorld.n) (p2 : ℝ) :
    pairProp (lwWorld.lightMass i) lwPole p2 = 1 / (p2 + 1) + (-1) / (p2 + 4) := by
  have hm : lwWorld.lightMass i = 1 := rfl
  have hpm : lwPole.mass = 2 := rfl
  have hpr : lwPole.residue = -1 := rfl
  unfold pairProp
  rw [hm, hpm, hpr]
  norm_num

theorem lw_energy (i : Fin lwWorld.n) (E : ℂ) :
    energyPropagator lwWorld i E = 1 / (E - 1) + (-1) / (E - lwPos) := by
  have hm : lwWorld.lightMass i = 1 := rfl
  have he : lwWorld.extraPoles i = [lwPole] := rfl
  have hpr : lwPole.residue = -1 := rfl
  have hpp : lwPole.pos = lwPos := rfl
  unfold energyPropagator
  rw [hm, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpr, hpp]
  first
    | (push_cast; ring)
    | push_cast
    | simp

theorem lw_key (p : ℝ) (hp : 0 < p) :
    p * (1 / (p + 1) + (-1) / (p + 4)) = 3 * p / ((p + 1) * (p + 4)) := by
  have h1 : p + 1 ≠ 0 := by linarith
  have h4 : p + 4 ≠ 0 := by linarith
  rw [eq_div_iff (mul_ne_zero h1 h4)]
  field_simp
  ring

theorem lw_tend :
    Filter.Tendsto (fun p : ℝ => p * (1 / (p + 1) + (-1) / (p + 4))) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun p : ℝ => 3 / p) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with p hp
    show (0 : ℝ) ≤ p * (1 / (p + 1) + (-1) / (p + 4))
    rw [lw_key p hp]
    positivity
  · filter_upwards [Filter.eventually_gt_atTop 0] with p hp
    show p * (1 / (p + 1) + (-1) / (p + 4)) ≤ 3 / p
    rw [lw_key p hp, div_le_div_iff₀ (by positivity) hp]
    nlinarith

theorem lw_pole (B ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℂ, ‖z - lwPos‖ < ε ∧ B < ‖1 / (z - 1) + (-1) / (z - lwPos)‖ := by
  set t : ℝ := min (ε / 2) (1 / (|B| + 3)) with ht
  have hB : 0 < |B| + 3 := by positivity
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have ht1 : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht2 : t ≤ 1 / (|B| + 3) := min_le_right _ _
  have hinv : |B| + 3 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    rw [le_div_iff₀ hB] at ht2
    nlinarith
  have hnt : ‖(t : ℂ)‖ = t := by
    first
      | exact Complex.norm_of_nonneg ht0.le
      | simp [abs_of_pos ht0]
  refine ⟨lwPos + (t : ℂ), ?_, ?_⟩
  · rw [add_sub_cancel_left, hnt]
    exact ht1
  · rw [add_sub_cancel_left]
    have him : (lwPos + (t : ℂ) - 1).im = 1 / 2 := by simp [lwPos]
    have hw0 : |(lwPos + (t : ℂ) - 1).im| ≤ ‖lwPos + (t : ℂ) - 1‖ := by
      first
        | exact Complex.abs_im_le_norm _
        | exact Complex.abs_im_le_abs _
    rw [him, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hw0
    have ha : ‖1 / (lwPos + (t : ℂ) - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
      linarith
    have hb : ‖(-1 : ℂ) / (t : ℂ)‖ = 1 / t := by
      rw [norm_div, norm_neg, norm_one, hnt]
    have htri := norm_sub_le (1 / (lwPos + (t : ℂ) - 1) + (-1) / (t : ℂ))
      (1 / (lwPos + (t : ℂ) - 1))
    rw [add_sub_cancel_left, hb] at htri
    have hBa := le_abs_self B
    linarith

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨lwWorld, ?_⟩
  intro i
  refine ⟨lwPole, by simp [lwWorld], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 : ℝ) < 2
    norm_num
  · norm_num [lwPole]
  · norm_num [lwPole]
  · show (0 : ℝ) < lwPos.im
    norm_num [lwPos]
  · intro B ε hε
    obtain ⟨z, hz1, hz2⟩ := lw_pole B ε hε
    refine ⟨z, hz1, ?_⟩
    rw [lw_energy]
    exact hz2
  · unfold PairUVFinite
    simp only [lw_pair]
    exact lw_tend
  · unfold UVFinite
    simp only [lw_prop]
    exact lw_tend

/-- Ordinary world: one species with no partner pole. -/
def plainWorld : World where
  n := 1
  n_pos := Nat.one_pos
  lightMass := fun _ => 1
  lightMass_pos := fun _ => one_pos
  extraPoles := fun _ => []
  pole_mass_pos := by intro i q hq; simp at hq
  pole_width_nonneg := by intro i q hq; simp at hq
  pole_re := by intro i q hq; simp at hq
  pole_im := by intro i q hq; simp at hq

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  obtain ⟨q, hq, _⟩ := h ⟨0, Nat.one_pos⟩
  simp [plainWorld] at hq

-- @@ Stmt
/-- Energy-plane propagator of the light pole together with one partner pole `q`. -/
def pairEnergy (m : ℝ) (q : Pole) (E : ℂ) : ℂ :=
  1 / (E - (m : ℂ)) + (q.residue : ℂ) / (E - q.pos)

/-- The pair propagator after summing the rescattering chain `D + D g D + D g D g D + ...`
for a constant complex contact coupling `g`. -/
def dressedPair (m : ℝ) (q : Pole) (g : ℂ) (E : ℂ) : ℂ :=
  pairEnergy m q E / (1 - g * pairEnergy m q E)

/-- Every species has a heavier unstable partner pole at height `width / 2` above the real
axis such that, for every constant complex coupling, the dressed pair is still singular at
height at least `width / 4`; and for some coupling every singularity of the dressed pair
is at height exactly `width / 4`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i,
    w.lightMass i < q.mass ∧ 0 < q.width ∧ q.pos.im = q.width / 2 ∧
    (∀ g : ℂ, ∃ z : ℂ, q.width / 4 ≤ z.im ∧
      PoleAt (dressedPair (w.lightMass i) q g) z) ∧
    (∃ g : ℂ, ∀ z : ℂ, PoleAt (dressedPair (w.lightMass i) q g) z →
      z.im = q.width / 4)

-- @@ Proof
theorem tend_frac (c : ℝ) :
    Filter.Tendsto (fun p : ℝ => p * (1 / (p + c))) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun p : ℝ => c / (p + c)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun p : ℝ => 1 - c / (p + c)) Filter.atTop (nhds (1 - 0)) :=
    h.const_sub (1 : ℝ)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-c)] with p hp
  have hpos : (0 : ℝ) < p + c := by linarith
  have hne : p + c ≠ 0 := hpos.ne'
  show 1 - c / (p + c) = p * (1 / (p + c))
  rw [eq_comm, mul_one_div, eq_sub_iff_add_eq, ← add_div, div_self hne]

/-- Ultraviolet cancellation by the partner alone fixes its residue to be `-1`. -/
theorem residue_eq (m : ℝ) (q : Pole) (h : PairUVFinite m q) : q.residue = -1 := by
  unfold PairUVFinite at h
  have h1 := tend_frac (m ^ 2)
  have h2 := (tend_frac (q.mass ^ 2)).const_mul q.residue
  have h3 := h1.add h2
  have h4 : Filter.Tendsto (fun p2 : ℝ => p2 * pairProp m q p2) Filter.atTop
      (nhds (1 + q.residue * 1)) := by
    refine h3.congr ?_
    intro p
    show p * (1 / (p + m ^ 2)) + q.residue * (p * (1 / (p + q.mass ^ 2)))
      = p * (1 / (p + m ^ 2) + q.residue / (p + q.mass ^ 2))
    ring
  have h5 := tendsto_nhds_unique h4 h
  linarith

/-- Denominator of the dressed pair after clearing fractions. -/
def clearedDen (m : ℝ) (q : Pole) (g E : ℂ) : ℂ :=
  (E - (m : ℂ)) * (E - q.pos) - g * ((E - q.pos) + (q.residue : ℂ) * (E - (m : ℂ)))

/-- The dressed pair as a single fraction. -/
def clearedForm (m : ℝ) (q : Pole) (g E : ℂ) : ℂ :=
  ((E - q.pos) + (q.residue : ℂ) * (E - (m : ℂ))) / clearedDen m q g E

theorem chain_alg (N P g : ℂ) (hP : P ≠ 0) :
    N / P / (1 - g * (N / P)) = N / (P - g * N) := by
  have h1 : 1 - g * (N / P) = (P - g * N) / P := by
    rw [sub_div, div_self hP, mul_div_assoc]
  have h2 : N / P * P = N := by field_simp
  rw [h1, div_div_eq_mul_div, h2]

theorem dressed_eq (m : ℝ) (q : Pole) (g E : ℂ) (hm : E - (m : ℂ) ≠ 0)
    (hp : E - q.pos ≠ 0) : dressedPair m q g E = clearedForm m q g E := by
  have hD : pairEnergy m q E =
      ((E - q.pos) + (q.residue : ℂ) * (E - (m : ℂ))) / ((E - (m : ℂ)) * (E - q.pos)) := by
    unfold pairEnergy
    rw [div_add_div _ _ hm hp]
    ring
  unfold dressedPair clearedForm clearedDen
  rw [hD]
  exact chain_alg _ _ g (mul_ne_zero hm hp)

/-- Where the cleared denominator is nonzero, the dressed pair is locally bounded. -/
theorem not_pole (m : ℝ) (q : Pole) (g z0 : ℂ) (hQ : clearedDen m q g z0 ≠ 0) :
    ¬ PoleAt (dressedPair m q g) z0 := by
  have hN : ContinuousAt
      (fun E : ℂ => (E - q.pos) + (q.residue : ℂ) * (E - (m : ℂ))) z0 := by
    fun_prop
  have hQc : ContinuousAt (fun E : ℂ => clearedDen m q g E) z0 := by
    unfold clearedDen
    fun_prop
  have hc : ContinuousAt (clearedForm m q g) z0 := by
    have h := hN.div hQc hQ
    exact h
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  intro hpole
  obtain ⟨z, hz1, hz2⟩ := hpole
    (max (‖clearedForm m q g z0‖ + 1)
      (max ‖dressedPair m q g (m : ℂ)‖ ‖dressedPair m q g q.pos‖)) δ hδ
  by_cases hzm : z = (m : ℂ)
  · rw [hzm] at hz2
    exact absurd hz2 (not_lt.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  by_cases hzp : z = q.pos
  · rw [hzp] at hz2
    exact absurd hz2 (not_lt.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
  rw [dressed_eq m q g z (sub_ne_zero.mpr hzm) (sub_ne_zero.mpr hzp)] at hz2
  have hd := hb (show dist z z0 < δ by rw [dist_eq_norm]; exact hz1)
  rw [dist_eq_norm] at hd
  have ht := norm_sub_norm_le (clearedForm m q g z) (clearedForm m q g z0)
  have hl := lt_of_le_of_lt (le_max_left _ _) hz2
  linarith

theorem ev_ne (a z0 : ℂ) : ∀ᶠ z in nhdsWithin z0 {z0}ᶜ, z ≠ a := by
  by_cases h : a = z0
  · rw [h]
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz
  · have h1 : ∀ᶠ z in nhds z0, z ≠ a :=
      isOpen_ne.mem_nhds (fun e => h e.symm)
    exact h1.filter_mono nhdsWithin_le_nhds

/-- With residue `-1`, every root of the cleared denominator is a genuine singularity. -/
theorem pole_at (m : ℝ) (q : Pole) (g z0 : ℂ) (hr : q.residue = -1)
    (hne : (m : ℂ) - q.pos ≠ 0) (hQ : clearedDen m q g z0 = 0) :
    PoleAt (dressedPair m q g) z0 := by
  intro B ε hε
  have hN : 0 < ‖(m : ℂ) - q.pos‖ := norm_pos_iff.mpr hne
  have hB : 0 < |B| + 1 := by positivity
  have hc : ContinuousAt (fun E : ℂ => clearedDen m q g E) z0 := by
    unfold clearedDen
    fun_prop
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.continuousAt_iff.mp hc (‖(m : ℂ) - q.pos‖ / (|B| + 1)) (div_pos hN hB)
  have e1 : ∀ᶠ z in nhds z0, z ∈ Metric.ball z0 (min δ ε) :=
    Metric.ball_mem_nhds z0 (lt_min hδ hε)
  have e2 : ∀ᶠ z in nhdsWithin z0 {z0}ᶜ, z ∈ Metric.ball z0 (min δ ε) :=
    e1.filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz, h1, h2, h3, h4⟩ :=
    (e2.and ((ev_ne (m : ℂ) z0).and ((ev_ne q.pos z0).and
      ((ev_ne z0 z0).and (ev_ne ((m : ℂ) + q.pos - z0) z0))))).exists
  rw [Metric.mem_ball, lt_min_iff] at hz
  refine ⟨z, by rw [← dist_eq_norm]; exact hz.2, ?_⟩
  rw [dressed_eq m q g z (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)]
  have hform : clearedForm m q g z = ((m : ℂ) - q.pos) / clearedDen m q g z := by
    have hnum : (z - q.pos) + (q.residue : ℂ) * (z - (m : ℂ)) = (m : ℂ) - q.pos := by
      rw [hr]
      push_cast
      ring
    unfold clearedForm
    rw [hnum]
  have hfac : clearedDen m q g z = (z - z0) * (z - ((m : ℂ) + q.pos - z0)) := by
    have h0 := hQ
    unfold clearedDen at h0 ⊢
    rw [hr] at h0 ⊢
    push_cast at h0 ⊢
    linear_combination h0
  have hQz : clearedDen m q g z ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h3) (sub_ne_zero.mpr h4)
  have hd : ‖clearedDen m q g z‖ < ‖(m : ℂ) - q.pos‖ / (|B| + 1) := by
    have h := hb hz.1
    simpa only [hQ, dist_zero_right] using h
  rw [hform, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hQz)]
  rw [lt_div_iff₀ hB] at hd
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg (clearedDen m q g z))
  nlinarith [norm_nonneg (clearedDen m q g z)]

theorem mid_im (m : ℝ) (p : ℂ) : (((m : ℂ) + p) / 2).im = p.im / 2 := by
  have h : ((m : ℂ) + p) / 2 = ((1 / 2 : ℝ) : ℂ) * ((m : ℂ) + p) := by
    push_cast
    ring
  rw [h, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im]
  ring

/-- For every coupling, one root of the denominator is at least as high as the midpoint of
the two original poles. -/
theorem exists_root (m : ℝ) (q : Pole) (g : ℂ) (hr : q.residue = -1) :
    ∃ z0 : ℂ, q.pos.im / 2 ≤ z0.im ∧ clearedDen m q g z0 = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self
    (((m : ℂ) - q.pos) / 2 * (((m : ℂ) - q.pos) / 2) + g * ((m : ℂ) - q.pos))
  have key : ∀ e : ℂ, e * e = d * d →
      clearedDen m q g (((m : ℂ) + q.pos) / 2 + e) = 0 := by
    intro e he
    unfold clearedDen
    rw [hr]
    push_cast
    linear_combination he - hd
  rcases le_total 0 d.im with h | h
  · refine ⟨((m : ℂ) + q.pos) / 2 + d, ?_, key d rfl⟩
    rw [Complex.add_im, mid_im]
    linarith
  · refine ⟨((m : ℂ) + q.pos) / 2 + (-d), ?_, key (-d) (by ring)⟩
    rw [Complex.add_im, mid_im, Complex.neg_im]
    linarith

/-- At the coupling `(M - m) / 4` the two poles merge at the midpoint. -/
theorem sharp (m : ℝ) (q : Pole) (hr : q.residue = -1) (z : ℂ)
    (hz : PoleAt (dressedPair m q ((q.pos - (m : ℂ)) / 4)) z) : z.im = q.pos.im / 2 := by
  have hQ : clearedDen m q ((q.pos - (m : ℂ)) / 4) z = 0 := by
    by_contra h
    exact not_pole m q _ z h hz
  have hs : (z - ((m : ℂ) + q.pos) / 2) * (z - ((m : ℂ) + q.pos) / 2) = 0 := by
    unfold clearedDen at hQ
    rw [hr] at hQ
    push_cast at hQ
    linear_combination hQ
  have hz' : z = ((m : ℂ) + q.pos) / 2 := sub_eq_zero.mp (mul_self_eq_zero.mp hs)
  rw [hz', mid_im]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i
  obtain ⟨q, hq, hmass, _, hwidth, him, _, hpair, _⟩ := hw i
  have hr : q.residue = -1 := residue_eq _ q hpair
  have hpos : q.pos.im = q.width / 2 := by
    have h := w.pole_im i q hq
    rw [abs_of_pos him] at h
    exact h
  have hne : ((w.lightMass i : ℝ) : ℂ) - q.pos ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at h1
    linarith
  refine ⟨q, hq, hmass, hwidth, hpos, ?_, ?_⟩
  · intro g
    obtain ⟨z0, hz0, hroot⟩ := exists_root (w.lightMass i) q g hr
    refine ⟨z0, ?_, pole_at (w.lightMass i) q g z0 hr hne hroot⟩
    linarith
  · refine ⟨(q.pos - ((w.lightMass i : ℝ) : ℂ)) / 4, ?_⟩
    intro z hz
    have h := sharp (w.lightMass i) q hr z hz
    linarith

/-- Same mass, width and acausal position as the Lee-Wick partner, still wrong-sign, but
with residue `-2`, so the ultraviolet cancellation fails. -/
def badPole : Pole := ⟨2, 1, -2, lwPos⟩

def badWorld : World where
  n := 1
  n_pos := Nat.one_pos
  lightMass := fun _ => 1
  lightMass_pos := fun _ => one_pos
  extraPoles := fun _ => [badPole]
  pole_mass_pos := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [badPole]
  pole_width_nonneg := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [badPole]
  pole_re := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [badPole, lwPos]
  pole_im := by
    intro i q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [badPole, lwPos]

def badG : ℂ := ⟨11 / 2, 7 / 2⟩
def badRootA : ℂ := ⟨-1, -1 / 2⟩
def badRootB : ℂ := ⟨-3 / 2, -5 / 2⟩

theorem bad_factor (z : ℂ) :
    clearedDen 1 badPole badG z = (z - badRootA) * (z - badRootB) := by
  have hr : badPole.residue = -2 := rfl
  have hp1 : badPole.pos.re = 2 := rfl
  have hp2 : badPole.pos.im = 1 / 2 := rfl
  have hg1 : badG.re = 11 / 2 := rfl
  have hg2 : badG.im = 7 / 2 := rfl
  have ha1 : badRootA.re = -1 := rfl
  have ha2 : badRootA.im = -1 / 2 := rfl
  have hb1 : badRootB.re = -3 / 2 := rfl
  have hb2 : badRootB.im = -5 / 2 := rfl
  unfold clearedDen
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hr, hp1, hp2, hg1, hg2, ha1, ha2, hb1, hb2]
    ring
  · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hr, hp1, hp2, hg1, hg2, ha1, ha2, hb1, hb2]
    ring

/-- Without the exact cancellation, a constant coupling removes the acausality. -/
theorem needs : ∃ w, ¬ Result w := by
  refine ⟨badWorld, ?_⟩
  intro h
  obtain ⟨q, hq, _, _, _, hall, _⟩ := h ⟨0, Nat.one_pos⟩
  have hq' : q ∈ [badPole] := hq
  rw [List.mem_singleton] at hq'
  subst hq'
  obtain ⟨z, hz, hp⟩ := hall badG
  have hp' : PoleAt (dressedPair 1 badPole badG) z := hp
  have hz' : (1 : ℝ) / 4 ≤ z.im := hz
  have ha2 : badRootA.im = -1 / 2 := rfl
  have hb2 : badRootB.im = -5 / 2 := rfl
  refine not_pole 1 badPole badG z ?_ hp'
  rw [bad_factor]
  refine mul_ne_zero ?_ ?_
  · intro h0
    have h1 := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.zero_im, ha2] at h1
    linarith
  · intro h0
    have h1 := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.zero_im, hb2] at h1
    linarith
