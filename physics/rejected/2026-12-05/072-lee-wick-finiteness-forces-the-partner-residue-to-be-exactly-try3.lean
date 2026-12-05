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
/-- Sum of the residues of all extra poles of species `i`. -/
def residueSum (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map Pole.residue).sum

/-- Zero total spectral weight, a partner of residue exactly `-1`, and a positive
`(M² - m²)/p⁴` tail of the light-plus-partner propagator. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, 1 + residueSum w i = 0 ∧
    ∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1 ∧
      0 < q.mass ^ 2 - w.lightMass i ^ 2 ∧
      Filter.Tendsto (fun p2 : ℝ => p2 ^ 2 * pairProp (w.lightMass i) q p2) Filter.atTop
        (nhds (q.mass ^ 2 - w.lightMass i ^ 2))

-- @@ Proof
lemma tend_frac (b r : ℝ) :
    Filter.Tendsto (fun p : ℝ => p * (r / (p + b))) Filter.atTop (nhds r) := by
  have h1 : Filter.Tendsto (fun p : ℝ => p + b) Filter.atTop Filter.atTop := by
    first
      | exact Filter.tendsto_atTop_add_const_right _ b Filter.tendsto_id
      | exact Filter.tendsto_id.atTop_add tendsto_const_nhds
  have h2 : Filter.Tendsto (fun p : ℝ => b / (p + b)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Filter.Tendsto (fun p : ℝ => r * (1 - b / (p + b))) Filter.atTop
      (nhds (r * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h2)
  simp only [sub_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-b)] with p hp
  have hne : p + b ≠ 0 := by linarith
  first
    | (rw [one_sub_div hne]; ring)
    | (field_simp; ring)
    | field_simp

lemma mul_list (p : ℝ) (L : List Pole) :
    p * (L.map (fun q => q.residue / (p + q.mass ^ 2))).sum =
      (L.map (fun q => p * (q.residue / (p + q.mass ^ 2)))).sum := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

lemma list_tend (L : List Pole) :
    Filter.Tendsto (fun p : ℝ => (L.map (fun q => p * (q.residue / (p + q.mass ^ 2)))).sum)
      Filter.atTop (nhds (L.map Pole.residue).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact tendsto_const_nhds
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (tend_frac _ _).add ih

lemma uv_limit (w : World) (i : Fin w.n) :
    Filter.Tendsto (fun p2 => p2 * propagator w i p2) Filter.atTop
      (nhds (1 + ((w.extraPoles i).map Pole.residue).sum)) := by
  have hA := tend_frac (w.lightMass i ^ 2) 1
  have hB := list_tend (w.extraPoles i)
  refine (hA.add hB).congr (fun p => ?_)
  show p * (1 / (p + w.lightMass i ^ 2)) +
      ((w.extraPoles i).map (fun q => p * (q.residue / (p + q.mass ^ 2)))).sum =
      p * propagator w i p
  unfold propagator
  rw [mul_add, mul_list]

lemma pair_limit (m : ℝ) (q : Pole) :
    Filter.Tendsto (fun p => p * pairProp m q p) Filter.atTop (nhds (1 + q.residue)) := by
  refine ((tend_frac (m ^ 2) 1).add (tend_frac (q.mass ^ 2) q.residue)).congr (fun p => ?_)
  show p * (1 / (p + m ^ 2)) + p * (q.residue / (p + q.mass ^ 2)) = p * pairProp m q p
  unfold pairProp
  rw [mul_add]

lemma pair_tail (m : ℝ) (q : Pole) (hr : q.residue = -1) :
    Filter.Tendsto (fun p : ℝ => p ^ 2 * pairProp m q p) Filter.atTop
      (nhds (q.mass ^ 2 - m ^ 2)) := by
  have hc : Filter.Tendsto (fun _ : ℝ => q.mass ^ 2 - m ^ 2) Filter.atTop
      (nhds (q.mass ^ 2 - m ^ 2)) := tendsto_const_nhds
  have h := (hc.mul (tend_frac (m ^ 2) 1)).mul (tend_frac (q.mass ^ 2) 1)
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with p hp
  have ha' : 0 < p + m ^ 2 := by have := sq_nonneg m; linarith
  have hb' : 0 < p + q.mass ^ 2 := by have := sq_nonneg q.mass; linarith
  have ha : p + m ^ 2 ≠ 0 := ha'.ne'
  have hb : p + q.mass ^ 2 ≠ 0 := hb'.ne'
  show (q.mass ^ 2 - m ^ 2) * (p * (1 / (p + m ^ 2))) * (p * (1 / (p + q.mass ^ 2))) =
      p ^ 2 * pairProp m q p
  unfold pairProp
  rw [hr]
  first
    | (field_simp; ring)
    | field_simp
    | (rw [div_add_div _ _ ha hb]; field_simp; ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h i
  obtain ⟨q, hq, hmq, _, _, _, _, hpair, huv⟩ := h i
  unfold PairUVFinite at hpair
  unfold UVFinite at huv
  have hsum : 1 + ((w.extraPoles i).map Pole.residue).sum = 0 :=
    tendsto_nhds_unique (uv_limit w i) huv
  have hr : q.residue = -1 := by
    have := tendsto_nhds_unique (pair_limit (w.lightMass i) q) hpair
    linarith
  refine ⟨hsum, q, hq, hmq, hr, ?_, pair_tail _ q hr⟩
  have hm := w.lightMass_pos i
  nlinarith [mul_pos (sub_pos.mpr hmq) (add_pos (hm.trans hmq) hm)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  have h0 := (h ⟨0, Nat.one_pos⟩).1
  simp [residueSum, plainWorld] at h0
