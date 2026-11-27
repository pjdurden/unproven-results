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
open Classical in
/-- Net residue at the complex energy `z`: the sum of the residues of all poles located at `z`. -/
def netResidue (L : List Pole) (z : ℂ) : ℝ :=
  (L.map (fun q => if q.pos = z then q.residue else 0)).sum

/-- Every species has an upper-half-plane (acausal) energy, heavier than its light pole,
carrying a nonzero net residue. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ z : ℂ, 0 < z.im ∧ w.lightMass i < z.re ∧
    netResidue (w.extraPoles i) z ≠ 0

-- @@ Proof
theorem net_bound (L : List Pole) (z0 : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ z : ℂ, ‖z - z0‖ < δ →
      ‖(L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
        - (netResidue L z0 : ℂ) / (z - z0)‖ ≤ C := by
  induction L with
  | nil => exact ⟨1, one_pos, 0, fun z _ => by simp [netResidue]⟩
  | cons q L ih =>
    obtain ⟨δ, hδ, C, hC⟩ := ih
    by_cases h : q.pos = z0
    · have hn : netResidue (q :: L) z0 = q.residue + netResidue L z0 := by
        first
          | (unfold netResidue; simp only [List.map_cons, List.sum_cons, if_pos h])
          | simp [netResidue, h]
      refine ⟨δ, hδ, C, fun z hz => ?_⟩
      have key : ((q :: L).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
          - (netResidue (q :: L) z0 : ℂ) / (z - z0)
          = (L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
            - (netResidue L z0 : ℂ) / (z - z0) := by
        rw [hn]
        simp only [List.map_cons, List.sum_cons]
        rw [h]
        push_cast
        ring
      rw [key]
      exact hC z hz
    · have hd : 0 < ‖q.pos - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hn : netResidue (q :: L) z0 = netResidue L z0 := by
        first
          | (unfold netResidue; simp only [List.map_cons, List.sum_cons, if_neg h, zero_add])
          | simp [netResidue, h]
      refine ⟨min δ (‖q.pos - z0‖ / 2), lt_min hδ (by linarith),
        C + 2 * ‖(q.residue : ℂ)‖ / ‖q.pos - z0‖, fun z hz => ?_⟩
      have hz1 : ‖z - z0‖ < δ := lt_of_lt_of_le hz (min_le_left _ _)
      have hz2 : ‖z - z0‖ < ‖q.pos - z0‖ / 2 := lt_of_lt_of_le hz (min_le_right _ _)
      have htri : ‖q.pos - z0‖ ≤ ‖z - q.pos‖ + ‖z - z0‖ := by
        have e : q.pos - z0 = -(z - q.pos) + (z - z0) := by ring
        have := norm_add_le (-(z - q.pos)) (z - z0)
        rw [norm_neg, ← e] at this
        exact this
      have hw : ‖q.pos - z0‖ / 2 < ‖z - q.pos‖ := by linarith
      have hwpos : 0 < ‖z - q.pos‖ := by linarith
      have hterm : ‖(q.residue : ℂ) / (z - q.pos)‖
          ≤ 2 * ‖(q.residue : ℂ)‖ / ‖q.pos - z0‖ := by
        rw [norm_div, div_le_div_iff₀ hwpos hd]
        nlinarith [norm_nonneg (q.residue : ℂ),
          mul_le_mul_of_nonneg_left hw.le (norm_nonneg (q.residue : ℂ))]
      have key : ((q :: L).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
          - (netResidue (q :: L) z0 : ℂ) / (z - z0)
          = (q.residue : ℂ) / (z - q.pos)
            + ((L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
              - (netResidue L z0 : ℂ) / (z - z0)) := by
        rw [hn]
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [key]
      have h1 := norm_add_le ((q.residue : ℂ) / (z - q.pos))
        ((L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
          - (netResidue L z0 : ℂ) / (z - z0))
      have h2 := hC z hz1
      linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i
  obtain ⟨q, hq, hm, _, _, him, hpole, _, _⟩ := hw i
  refine ⟨q.pos, him, by rw [w.pole_re i q hq]; exact hm, ?_⟩
  intro hS
  obtain ⟨δ, hδ, C, hC⟩ := net_bound (w.extraPoles i) q.pos
  obtain ⟨z, hz, hB⟩ := hpole (2 / q.pos.im + C) (min δ (q.pos.im / 2))
    (lt_min hδ (by linarith))
  have hz1 : ‖z - q.pos‖ < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : ‖z - q.pos‖ < q.pos.im / 2 := lt_of_lt_of_le hz (min_le_right _ _)
  have hzim : q.pos.im / 2 < z.im := by
    have h1 : |(z - q.pos).im| ≤ ‖z - q.pos‖ := by
      first
        | exact Complex.abs_im_le_norm _
        | exact Complex.abs_im_le_abs _
    have h2 : (z - q.pos).im = z.im - q.pos.im := Complex.sub_im _ _
    rw [h2] at h1
    have h3 := neg_abs_le (z.im - q.pos.im)
    linarith
  have hlight : ‖1 / (z - (w.lightMass i : ℂ))‖ ≤ 2 / q.pos.im := by
    have h1 : |(z - (w.lightMass i : ℂ)).im| ≤ ‖z - (w.lightMass i : ℂ)‖ := by
      first
        | exact Complex.abs_im_le_norm _
        | exact Complex.abs_im_le_abs _
    have h2 : (z - (w.lightMass i : ℂ)).im = z.im := by simp
    rw [h2] at h1
    have h3 := le_abs_self z.im
    have hpos : 0 < ‖z - (w.lightMass i : ℂ)‖ := by linarith
    rw [norm_div, norm_one, div_le_div_iff₀ hpos him]
    linarith
  have hsum := hC z hz1
  rw [hS] at hsum
  simp only [Complex.ofReal_zero, zero_div, sub_zero] at hsum
  have hf : energyPropagator w i z = 1 / (z - (w.lightMass i : ℂ)) +
      ((w.extraPoles i).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum := rfl
  rw [hf] at hB
  have := norm_add_le (1 / (z - (w.lightMass i : ℂ)))
    (((w.extraPoles i).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum)
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  obtain ⟨z, _, _, hz⟩ := h ⟨0, Nat.one_pos⟩
  have he : plainWorld.extraPoles ⟨0, Nat.one_pos⟩ = [] := rfl
  rw [he] at hz
  apply hz
  simp [netResidue]
