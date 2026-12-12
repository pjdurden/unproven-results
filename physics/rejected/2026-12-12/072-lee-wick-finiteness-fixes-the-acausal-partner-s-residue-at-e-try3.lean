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
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, 0 < q.pos.im ∧ w.lightMass i < q.mass ∧
    q.residue = -1 ∧ ((w.extraPoles i).map (fun q => q.residue)).sum = -1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ E : ℂ, R < ‖E‖ → ‖E * energyPropagator w i E‖ < ε

-- @@ Proof
lemma tend_term (r c : ℝ) :
    Filter.Tendsto (fun p : ℝ => p * (r / (p + c))) Filter.atTop (nhds r) := by
  have hpc : Filter.Tendsto (fun p : ℝ => p + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_add tendsto_const_nhds
  have h1 : Filter.Tendsto (fun p : ℝ => r - r * c / (p + c)) Filter.atTop (nhds (r - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpc)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-c)] with p hp
  have hne : p + c ≠ 0 := by
    have : 0 < p + c := by linarith
    exact this.ne'
  first
    | (field_simp; ring)
    | field_simp

lemma tend_list (L : List Pole) :
    Filter.Tendsto (fun p : ℝ => p * (L.map (fun q => q.residue / (p + q.mass ^ 2))).sum)
      Filter.atTop (nhds (L.map (fun q => q.residue)).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero]
    exact tendsto_const_nhds
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (tend_term q.residue (q.mass ^ 2)).add ih

lemma resid_sum (w : World) (i : Fin w.n) (h : UVFinite w i) :
    ((w.extraPoles i).map (fun q => q.residue)).sum = -1 := by
  unfold UVFinite at h
  have h2 : Filter.Tendsto (fun p => p * propagator w i p) Filter.atTop
      (nhds (1 + ((w.extraPoles i).map (fun q => q.residue)).sum)) := by
    refine ((tend_term 1 (w.lightMass i ^ 2)).add (tend_list (w.extraPoles i))).congr' ?_
    exact Filter.Eventually.of_forall (fun p => by simp only [propagator]; ring)
  have := tendsto_nhds_unique h h2
  linarith

lemma pair_resid (m : ℝ) (q : Pole) (h : PairUVFinite m q) : q.residue = -1 := by
  unfold PairUVFinite at h
  have h2 : Filter.Tendsto (fun p => p * pairProp m q p) Filter.atTop
      (nhds (1 + q.residue)) := by
    refine ((tend_term 1 (m ^ 2)).add (tend_term q.residue (q.mass ^ 2))).congr' ?_
    exact Filter.Eventually.of_forall (fun p => by simp only [pairProp]; ring)
  have := tendsto_nhds_unique h h2
  linarith

lemma sum_nonneg_map (L : List Pole) (f : Pole → ℝ) (hf : ∀ q, 0 ≤ f q) :
    0 ≤ (L.map f).sum :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact hf y)

lemma term_bound (r : ℝ) (a E : ℂ) (h : 2 * ‖a‖ ≤ ‖E‖) (hE : 0 < ‖E‖) :
    ‖E * ((r : ℂ) / (E - a)) - (r : ℂ)‖ ≤ 2 * (|r| * ‖a‖) / ‖E‖ := by
  have hEa : ‖E‖ / 2 ≤ ‖E - a‖ := by
    have := norm_sub_norm_le E a
    linarith
  have hne : E - a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hEa
    linarith
  have heq : E * ((r : ℂ) / (E - a)) - (r : ℂ) = (r : ℂ) * a / (E - a) := by
    first
      | (field_simp; ring)
      | field_simp
  have hr : ‖(r : ℂ)‖ = |r| := by simp
  rw [heq, norm_div, norm_mul, hr]
  rw [div_le_div_iff₀ (by linarith) hE]
  have h0 : 0 ≤ |r| * ‖a‖ := by positivity
  nlinarith

lemma list_bound (E : ℂ) (hE : 0 < ‖E‖) (L : List Pole) :
    2 * (L.map (fun q => ‖q.pos‖)).sum ≤ ‖E‖ →
    ‖E * (L.map (fun q => (q.residue : ℂ) / (E - q.pos))).sum -
        (L.map (fun q => (q.residue : ℂ))).sum‖ ≤
      2 * (L.map (fun q => |q.residue| * ‖q.pos‖)).sum / ‖E‖ := by
  induction L with
  | nil => intro _; simp
  | cons q L ih =>
    intro h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hL0 : 0 ≤ (L.map (fun q => ‖q.pos‖)).sum :=
      sum_nonneg_map L (fun q => ‖q.pos‖) (fun q => norm_nonneg _)
    have hq0 : 0 ≤ ‖q.pos‖ := norm_nonneg _
    have h1 := term_bound q.residue q.pos E (by linarith) hE
    have h2 := ih (by linarith)
    have heq : E * ((q.residue : ℂ) / (E - q.pos) +
          (L.map (fun q => (q.residue : ℂ) / (E - q.pos))).sum) -
        ((q.residue : ℂ) + (L.map (fun q => (q.residue : ℂ))).sum) =
        (E * ((q.residue : ℂ) / (E - q.pos)) - (q.residue : ℂ)) +
        (E * (L.map (fun q => (q.residue : ℂ) / (E - q.pos))).sum -
          (L.map (fun q => (q.residue : ℂ))).sum) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have hsplit : 2 * (|q.residue| * ‖q.pos‖ +
          (L.map (fun q => |q.residue| * ‖q.pos‖)).sum) / ‖E‖ =
        2 * (|q.residue| * ‖q.pos‖) / ‖E‖ +
          2 * (L.map (fun q => |q.residue| * ‖q.pos‖)).sum / ‖E‖ := by ring
    rw [hsplit]
    linarith

lemma cast_sum (L : List Pole) :
    (L.map (fun q => (q.residue : ℂ))).sum = (((L.map (fun q => q.residue)).sum : ℝ) : ℂ) := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, ih]

lemma energy_decay (w : World) (i : Fin w.n)
    (hs : ((w.extraPoles i).map (fun q => q.residue)).sum = -1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ E : ℂ, R < ‖E‖ → ‖E * energyPropagator w i E‖ < ε := by
  intro ε hε
  have hA0 : 0 ≤ ((w.extraPoles i).map (fun q => ‖q.pos‖)).sum :=
    sum_nonneg_map _ (fun q => ‖q.pos‖) (fun q => norm_nonneg _)
  have hmn : 0 ≤ ‖((w.lightMass i : ℝ) : ℂ)‖ := norm_nonneg _
  refine ⟨max (2 * ‖((w.lightMass i : ℝ) : ℂ)‖ +
      2 * ((w.extraPoles i).map (fun q => ‖q.pos‖)).sum + 1)
      ((2 * (1 * ‖((w.lightMass i : ℝ) : ℂ)‖) +
        2 * ((w.extraPoles i).map (fun q => |q.residue| * ‖q.pos‖)).sum) / ε),
      fun E hE => ?_⟩
  have hE1 := lt_of_le_of_lt (le_max_left _ _) hE
  have hE2 := lt_of_le_of_lt (le_max_right _ _) hE
  have hEpos : 0 < ‖E‖ := by linarith
  have b1 := term_bound 1 ((w.lightMass i : ℝ) : ℂ) E (by linarith) hEpos
  have b2 := list_bound E hEpos (w.extraPoles i) (by linarith)
  have hsC : ((w.extraPoles i).map (fun q => (q.residue : ℂ))).sum = -1 := by
    rw [cast_sum, hs]; simp
  have heq : E * energyPropagator w i E =
      (E * (((1 : ℝ) : ℂ) / (E - ((w.lightMass i : ℝ) : ℂ))) - ((1 : ℝ) : ℂ)) +
      (E * ((w.extraPoles i).map (fun q => (q.residue : ℂ) / (E - q.pos))).sum -
        ((w.extraPoles i).map (fun q => (q.residue : ℂ))).sum) := by
    rw [hsC]
    unfold energyPropagator
    push_cast
    ring
  rw [heq]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [abs_one] at b1
  have hK : (2 * (1 * ‖((w.lightMass i : ℝ) : ℂ)‖) +
        2 * ((w.extraPoles i).map (fun q => |q.residue| * ‖q.pos‖)).sum) / ‖E‖ < ε := by
    rw [div_lt_iff₀ hEpos]
    rw [div_lt_iff₀ hε] at hE2
    nlinarith
  have hsplit : (2 * (1 * ‖((w.lightMass i : ℝ) : ℂ)‖) +
        2 * ((w.extraPoles i).map (fun q => |q.residue| * ‖q.pos‖)).sum) / ‖E‖ =
      2 * (1 * ‖((w.lightMass i : ℝ) : ℂ)‖) / ‖E‖ +
        2 * ((w.extraPoles i).map (fun q => |q.residue| * ‖q.pos‖)).sum / ‖E‖ := by ring
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i
  obtain ⟨q, hq, hm, _hr, _hwd, him, _hpole, hpair, huv⟩ := hw i
  have hs := resid_sum w i huv
  exact ⟨q, hq, him, hm, pair_resid _ q hpair, hs, energy_decay w i hs⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  obtain ⟨q, hq, _⟩ := h ⟨0, Nat.one_pos⟩
  simp [plainWorld] at hq
