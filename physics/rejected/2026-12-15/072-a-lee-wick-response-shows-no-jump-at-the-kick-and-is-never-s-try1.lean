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
/-- Time-domain amplitude carried by one pole: `r · e^{-i E₀ t}`. -/
def wave (q : Pole) (t : ℝ) : ℂ :=
  (q.residue : ℂ) * Complex.exp (-Complex.I * q.pos * (t : ℂ))

/-- Contribution of the poles in the upper half energy plane. Closing the energy contour
above gives `+i r e^{-i E₀ t}`, which is the response at times `t < 0`. -/
def precursor (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  Complex.I *
    ((w.extraPoles i).map (fun q => if 0 < q.pos.im then wave q t else 0)).sum

/-- Contribution of the light pole and of all poles that are not in the upper half plane.
Closing the energy contour below gives `-i r e^{-i E₀ t}`, the response at `t ≥ 0`. -/
def aftermath (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  -Complex.I *
    (Complex.exp (-Complex.I * (w.lightMass i : ℂ) * (t : ℂ)) +
      ((w.extraPoles i).map (fun q => if 0 < q.pos.im then 0 else wave q t)).sum)

/-- Response of species `i` at time `t` to a sharp kick at time `0`. -/
def response (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  if 0 ≤ t then aftermath w i t else precursor w i t

/-- The response has no jump anywhere, in particular none at the kick, and every open
time interval before the kick contains a moment of nonzero response. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    Continuous (response w i) ∧
    ∀ a b : ℝ, a < b → b ≤ 0 → ∃ t ∈ Set.Ioo a b, response w i t ≠ 0

-- @@ Proof
/-! Step 1 and 2: UV finiteness forces the residues to sum to zero. -/

theorem tend_pole (r c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun p : ℝ => p * (r / (p + c))) Filter.atTop (nhds r) := by
  have h1 : Filter.Tendsto (fun p : ℝ => p + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id
  have h2 : Filter.Tendsto (fun p : ℝ => r * c / (p + c)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  have h0 : Filter.Tendsto (fun _ : ℝ => r) Filter.atTop (nhds r) := tendsto_const_nhds
  have h3 := h0.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with p hp
  have hpc : p + c ≠ 0 := ne_of_gt (by linarith)
  show r - r * c / (p + c) = p * (r / (p + c))
  rw [sub_eq_iff_eq_add, mul_div_assoc', ← add_div, eq_div_iff hpc]
  ring

theorem tend_list (L : List Pole) :
    Filter.Tendsto
      (fun p : ℝ => p * (L.map (fun q => q.residue / (p + q.mass ^ 2))).sum)
      Filter.atTop (nhds (L.map (fun q => q.residue)).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero]
    exact tendsto_const_nhds
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (tend_pole q.residue (q.mass ^ 2) (sq_nonneg _)).add ih

theorem residue_sum (w : World) (i : Fin w.n) (h : UVFinite w i) :
    1 + ((w.extraPoles i).map (fun q => q.residue)).sum = 0 := by
  have h1 := (tend_pole 1 (w.lightMass i ^ 2) (sq_nonneg _)).add
    (tend_list (w.extraPoles i))
  have h2 : Filter.Tendsto (fun p2 => p2 * propagator w i p2) Filter.atTop
      (nhds (1 + ((w.extraPoles i).map (fun q => q.residue)).sum)) := by
    refine h1.congr (fun p => ?_)
    unfold propagator
    exact (mul_add _ _ _).symm
  exact tendsto_nhds_unique h2 h

/-! Step 3: no jump at the kick. -/

theorem wave_zero (q : Pole) : wave q 0 = (q.residue : ℂ) := by
  unfold wave
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

theorem wave_cont (q : Pole) : Continuous (fun t : ℝ => wave q t) := by
  show Continuous (fun t : ℝ =>
    (q.residue : ℂ) * Complex.exp (-Complex.I * q.pos * (t : ℂ)))
  first
    | fun_prop
    | exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

theorem cont_sum (L : List Pole) (f : Pole → ℝ → ℂ) (hf : ∀ q, Continuous (f q)) :
    Continuous (fun t : ℝ => (L.map (fun q => f q t)).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact continuous_const
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf q).add ih

theorem split_zero (L : List Pole) :
    (L.map (fun q => if 0 < q.pos.im then wave q 0 else 0)).sum +
      (L.map (fun q => if 0 < q.pos.im then 0 else wave q 0)).sum =
    (((L.map (fun q => q.residue)).sum : ℝ) : ℂ) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
    rw [← ih]
    have hw := wave_zero q
    by_cases h : 0 < q.pos.im
    · simp only [if_pos h, hw]
      ring
    · simp only [if_neg h, hw]
      ring

theorem precursor_cont (w : World) (i : Fin w.n) :
    Continuous (fun t : ℝ => precursor w i t) := by
  unfold precursor
  refine continuous_const.mul
    (cont_sum (w.extraPoles i) (fun q t => if 0 < q.pos.im then wave q t else 0) ?_)
  intro q
  by_cases h : 0 < q.pos.im
  · simp only [if_pos h]
    exact wave_cont q
  · simp only [if_neg h]
    exact continuous_const

theorem aftermath_cont (w : World) (i : Fin w.n) :
    Continuous (fun t : ℝ => aftermath w i t) := by
  unfold aftermath
  have h1 : Continuous (fun t : ℝ =>
      Complex.exp (-Complex.I * (w.lightMass i : ℂ) * (t : ℂ))) := by
    first
      | fun_prop
      | exact Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)
  have h2 : Continuous (fun t : ℝ =>
      ((w.extraPoles i).map (fun q => if 0 < q.pos.im then 0 else wave q t)).sum) := by
    refine cont_sum (w.extraPoles i)
      (fun q t => if 0 < q.pos.im then 0 else wave q t) ?_
    intro q
    by_cases h : 0 < q.pos.im
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact wave_cont q
  exact continuous_const.mul (h1.add h2)

theorem match_zero (w : World) (i : Fin w.n) (h : UVFinite w i) :
    aftermath w i 0 = precursor w i 0 := by
  have s := split_zero (w.extraPoles i)
  have r := residue_sum w i h
  have rc := congrArg (fun x : ℝ => (x : ℂ)) r
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_zero] at rc
  rw [← s] at rc
  have e : Complex.exp (-Complex.I * (w.lightMass i : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  unfold aftermath precursor
  rw [e]
  linear_combination (-Complex.I) * rc

theorem response_cont (w : World) (i : Fin w.n) (h : UVFinite w i) :
    Continuous (response w i) := by
  have hr : response w i =
      fun t : ℝ => if 0 ≤ t then aftermath w i t else precursor w i t := rfl
  rw [hr]
  have hmatch : ∀ t : ℝ, (0 : ℝ) = t → aftermath w i t = precursor w i t := by
    intro t ht
    rw [← ht]
    exact match_zero w i h
  exact Continuous.if_le (aftermath_cont w i) (precursor_cont w i)
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    (continuous_id : Continuous (fun t : ℝ => t)) hmatch

/-! Step 4: grouping poles by position. -/

/-- Total residue of the list `L` at the position `z`. -/
def coef (L : List Pole) (z : ℂ) : ℂ :=
  (L.map (fun q => if q.pos = z then (q.residue : ℂ) else 0)).sum

theorem regroup (g : ℂ → ℂ) (S : Finset ℂ) (L : List Pole) :
    (∀ q ∈ L, q.pos ∈ S) →
    (L.map (fun q => (q.residue : ℂ) * g q.pos)).sum = ∑ z ∈ S, coef L z * g z := by
  induction L with
  | nil =>
    intro _
    simp [coef]
  | cons q L ih =>
    intro hS
    have h1 := ih (fun p hp => hS p (List.mem_cons_of_mem q hp))
    have h2 : ∀ z, coef (q :: L) z =
        (if q.pos = z then (q.residue : ℂ) else 0) + coef L z := by
      intro z
      simp only [coef, List.map_cons, List.sum_cons]
    have hmem : q.pos ∈ S := hS q (by simp)
    have h3 : ∑ z ∈ S, (if q.pos = z then (q.residue : ℂ) else 0) * g z =
        (q.residue : ℂ) * g q.pos := by
      rw [Finset.sum_eq_single q.pos]
      · rw [if_pos rfl]
      · intro z _ hz
        rw [if_neg (fun h => hz h.symm), zero_mul]
      · intro hn
        exact absurd hmem hn
    simp only [List.map_cons, List.sum_cons]
    rw [h1, ← h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [h2 z]
    ring

theorem precursor_regroup (L : List Pole) (S : Finset ℂ)
    (hS : ∀ q ∈ L, q.pos ∈ S) (t : ℝ) :
    (L.map (fun q => if 0 < q.pos.im then wave q t else 0)).sum =
      ∑ z ∈ S, (if 0 < z.im then coef L z else 0) *
        Complex.exp (-Complex.I * z * (t : ℂ)) := by
  have h := regroup
    (fun z => if 0 < z.im then Complex.exp (-Complex.I * z * (t : ℂ)) else 0) S L hS
  have e1 : (fun q : Pole => if 0 < q.pos.im then wave q t else 0) =
      fun q : Pole => (q.residue : ℂ) *
        (if 0 < q.pos.im then Complex.exp (-Complex.I * q.pos * (t : ℂ)) else 0) := by
    funext q
    by_cases hq : 0 < q.pos.im
    · rw [if_pos hq, if_pos hq]
      rfl
    · rw [if_neg hq, if_neg hq, mul_zero]
  rw [e1]
  refine h.trans ?_
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hz : 0 < z.im
  · simp only [if_pos hz]
  · simp only [if_neg hz, mul_zero, zero_mul]

/-! Step 5: distinct exponentials are independent on every open interval. -/

theorem deriv_sum (S : Finset ℂ) (c : ℂ → ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ z ∈ S, c z * Complex.exp (-Complex.I * z * (x : ℂ)))
      (∑ z ∈ S, c z * (-Complex.I * z) * Complex.exp (-Complex.I * z * (t : ℂ))) t := by
  classical
  have ht : ∀ z : ℂ, HasDerivAt
      (fun x : ℝ => c z * Complex.exp (-Complex.I * z * (x : ℂ)))
      (c z * (-Complex.I * z) * Complex.exp (-Complex.I * z * (t : ℂ))) t := by
    intro z
    have h1 : HasDerivAt (fun x : ℂ => -Complex.I * z * x) (-Complex.I * z) (t : ℂ) := by
      have h := (hasDerivAt_id' (t : ℂ)).const_mul (-Complex.I * z)
      rw [mul_one] at h
      exact h
    have h2 := (h1.cexp).const_mul (c z)
    have h3 := h2.comp_ofReal
    have e : c z * (-Complex.I * z) * Complex.exp (-Complex.I * z * (t : ℂ)) =
        c z * (Complex.exp (-Complex.I * z * (t : ℂ)) * (-Complex.I * z)) := by ring
    rw [e]
    exact h3
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty]
    exact hasDerivAt_const t (0 : ℂ)
  · intro y s hy ih
    simp only [Finset.sum_insert hy]
    exact (ht y).add ih

theorem indep (a b : ℝ) (hab : a < b) (S : Finset ℂ) :
    ∀ c : ℂ → ℂ,
      (∀ t ∈ Set.Ioo a b,
        ∑ z ∈ S, c z * Complex.exp (-Complex.I * z * (t : ℂ)) = 0) →
      ∀ z ∈ S, c z = 0 := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro c _ z hz
    simp at hz
  · intro y s hy ih c h
    have key : ∀ t ∈ Set.Ioo a b,
        ∑ z ∈ s, (c z * (z - y)) * Complex.exp (-Complex.I * z * (t : ℂ)) = 0 := by
      intro t ht
      have hd := deriv_sum (insert y s) c t
      have h0 : HasDerivAt
          (fun x : ℝ => ∑ z ∈ insert y s, c z * Complex.exp (-Complex.I * z * (x : ℂ)))
          0 t := by
        refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact h x hx
      have he := hd.unique h0
      have h1 := h t ht
      rw [Finset.sum_insert hy] at he
      rw [Finset.sum_insert hy] at h1
      have e : ∑ z ∈ s, (c z * (z - y)) * Complex.exp (-Complex.I * z * (t : ℂ)) =
          Complex.I * (∑ z ∈ s, c z * (-Complex.I * z) *
            Complex.exp (-Complex.I * z * (t : ℂ))) -
          y * ∑ z ∈ s, c z * Complex.exp (-Complex.I * z * (t : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        linear_combination
          (c z * z * Complex.exp (-Complex.I * z * (t : ℂ))) * Complex.I_mul_I
      rw [e]
      linear_combination Complex.I * he - y * h1 +
        (y * c y * Complex.exp (-Complex.I * y * (t : ℂ))) * Complex.I_mul_I
    have hs : ∀ z ∈ s, c z = 0 := by
      intro z hz
      have h1 : c z * (z - y) = 0 := ih (fun z => c z * (z - y)) key z hz
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exfalso
        have h3 : z = y := sub_eq_zero.mp h2
        rw [h3] at hz
        exact hy hz
    have hcy : c y = 0 := by
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∈ Set.Ioo a b :=
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
      have h1 := h t ht
      have h2 : ∑ z ∈ s, c z * Complex.exp (-Complex.I * z * (t : ℂ)) = 0 :=
        Finset.sum_eq_zero (fun z hz => by rw [hs z hz, zero_mul])
      rw [Finset.sum_insert hy, h2, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Complex.exp_ne_zero _)
    intro z hz
    rcases Finset.mem_insert.mp hz with h1 | h1
    · rw [h1]
      exact hcy
    · exact hs z h1

/-! Step 6: zero total residue means no singularity. -/

theorem cont_inv (a z₀ : ℂ) (h : z₀ ≠ a) :
    ContinuousAt (fun E : ℂ => 1 / (E - a)) z₀ := by
  have h1 : ContinuousAt (fun E : ℂ => E - a) z₀ :=
    (continuous_id.sub continuous_const).continuousAt
  have h2 := h1.inv₀ (sub_ne_zero.mpr h)
  simp only [one_div]
  exact h2

theorem cont_fin (S : Finset ℂ) (f : ℂ → ℂ → ℂ) (z₀ : ℂ) :
    (∀ z ∈ S, ContinuousAt (f z) z₀) →
    ContinuousAt (fun E => ∑ z ∈ S, f z E) z₀ := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact continuousAt_const
  · intro y s hy ih h
    simp only [Finset.sum_insert hy]
    exact (h y (Finset.mem_insert_self y s)).add
      (ih (fun z hz => h z (Finset.mem_insert_of_mem hz)))

theorem no_pole (w : World) (i : Fin w.n) (S : Finset ℂ)
    (hS : ∀ q ∈ w.extraPoles i, q.pos ∈ S) (z₀ : ℂ) (him : 0 < z₀.im)
    (hc : coef (w.extraPoles i) z₀ = 0) :
    ¬ PoleAt (energyPropagator w i) z₀ := by
  have hcont : ContinuousAt (energyPropagator w i) z₀ := by
    have he : energyPropagator w i = fun E : ℂ =>
        1 / (E - (w.lightMass i : ℂ)) +
          ∑ z ∈ S, coef (w.extraPoles i) z * (1 / (E - z)) := by
      funext E
      have h : ((w.extraPoles i).map (fun q => (q.residue : ℂ) / (E - q.pos))).sum =
          ∑ z ∈ S, coef (w.extraPoles i) z * (1 / (E - z)) := by
        have e : (fun q : Pole => (q.residue : ℂ) / (E - q.pos)) =
            fun q : Pole => (q.residue : ℂ) * (1 / (E - q.pos)) := by
          funext q
          rw [mul_one_div]
        rw [e]
        exact regroup (fun z => 1 / (E - z)) S _ hS
      unfold energyPropagator
      rw [h]
    rw [he]
    have hA : ContinuousAt (fun E : ℂ => 1 / (E - (w.lightMass i : ℂ))) z₀ := by
      refine cont_inv _ _ ?_
      intro h
      have h1 := congrArg Complex.im h
      rw [Complex.ofReal_im] at h1
      linarith
    have hB : ContinuousAt
        (fun E : ℂ => ∑ z ∈ S, coef (w.extraPoles i) z * (1 / (E - z))) z₀ := by
      refine cont_fin S (fun z E => coef (w.extraPoles i) z * (1 / (E - z))) z₀ ?_
      intro z _
      show ContinuousAt (fun E : ℂ => coef (w.extraPoles i) z * (1 / (E - z))) z₀
      by_cases hz : z = z₀
      · have h0 : (fun E : ℂ => coef (w.extraPoles i) z * (1 / (E - z))) =
            fun _ : ℂ => (0 : ℂ) := by
          funext E
          rw [hz, hc, zero_mul]
        rw [h0]
        exact continuousAt_const
      · have hk : ContinuousAt (fun _ : ℂ => coef (w.extraPoles i) z) z₀ :=
          continuousAt_const
        exact hk.mul (cont_inv z z₀ (fun h => hz h.symm))
    exact hA.add hB
  intro hp
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨z, hz1, hz2⟩ := hp (‖energyPropagator w i z₀‖ + 1) δ hδ
  have h3 : dist (energyPropagator w i z) (energyPropagator w i z₀) < 1 :=
    h (by rw [dist_eq_norm]; exact hz1)
  rw [dist_eq_norm] at h3
  have h4 := norm_sub_norm_le (energyPropagator w i z) (energyPropagator w i z₀)
  linarith

/-! Step 7: no silent interval before the kick. -/

theorem loud (w : World) (i : Fin w.n) (q : Pole) (hq : q ∈ w.extraPoles i)
    (him : 0 < q.pos.im) (hp : PoleAt (energyPropagator w i) q.pos)
    (a b : ℝ) (hab : a < b) (hb : b ≤ 0) :
    ∃ t ∈ Set.Ioo a b, response w i t ≠ 0 := by
  by_contra hcon
  have hz : ∀ t ∈ Set.Ioo a b, response w i t = 0 := by
    intro t ht
    by_contra h
    exact hcon ⟨t, ht, h⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ p ∈ w.extraPoles i, p.pos ∈ S := by
    refine ⟨((w.extraPoles i).map (fun p => p.pos)).toFinset, ?_⟩
    intro p hp'
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨p, hp', rfl⟩
  have hsum : ∀ t ∈ Set.Ioo a b,
      ∑ z ∈ S, (if 0 < z.im then coef (w.extraPoles i) z else 0) *
        Complex.exp (-Complex.I * z * (t : ℂ)) = 0 := by
    intro t ht
    have h1 := hz t ht
    have htn : ¬ (0 ≤ t) := not_le.mpr (lt_of_lt_of_le ht.2 hb)
    unfold response at h1
    rw [if_neg htn] at h1
    unfold precursor at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    rw [precursor_regroup _ S hS t] at h2
    exact h2
  have hc : (if 0 < q.pos.im then coef (w.extraPoles i) q.pos else 0) = 0 :=
    indep a b hab S (fun z => if 0 < z.im then coef (w.extraPoles i) z else 0)
      hsum q.pos (hS q hq)
  rw [if_pos him] at hc
  exact no_pole w i S hS q.pos him hc hp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h i
  obtain ⟨q, hq, _, _, _, him, hp, _, huv⟩ := h i
  exact ⟨response_cont w i huv,
    fun a b hab hb => loud w i q hq him hp a b hab hb⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  obtain ⟨t, ht, hne⟩ := (h ⟨0, Nat.one_pos⟩).2 (-1) 0 (by norm_num) le_rfl
  apply hne
  unfold response
  rw [if_neg (not_le.mpr ht.2)]
  unfold precursor
  simp [plainWorld]
