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
/-- Energy-space amplitude of a finite train of kicks: a kick of strength `a t` at each
time `t` in the finite set `T`. -/
def drive (T : Finset ℝ) (a : ℝ → ℝ) (E : ℂ) : ℂ :=
  ∑ t ∈ T, (a t : ℂ) * Complex.exp (Complex.I * E * (t : ℂ))

/-- Energy-space response of species `i` to the kick train `(T, a)`. -/
def driven (w : World) (i : Fin w.n) (T : Finset ℝ) (a : ℝ → ℝ) (E : ℂ) : ℂ :=
  drive T a E * energyPropagator w i E

/-- Every species has an upper-half-plane energy `z₀`, heavier than its light mass, such that
every train of positive kicks lasting less than `π / Re z₀` leaves the response singular
at `z₀`, while some train of positive kicks lasting at most `π / Re z₀` removes
that singularity. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ z₀ : ℂ, w.lightMass i < z₀.re ∧ 0 < z₀.im ∧
    (∀ (T : Finset ℝ) (a : ℝ → ℝ), T.Nonempty → (∀ t ∈ T, 0 < a t) →
      (∀ s ∈ T, ∀ t ∈ T, t - s < Real.pi / z₀.re) →
      PoleAt (driven w i T a) z₀) ∧
    (∃ (T : Finset ℝ) (a : ℝ → ℝ), T.Nonempty ∧ (∀ t ∈ T, 0 < a t) ∧
      (∀ s ∈ T, ∀ t ∈ T, t - s ≤ Real.pi / z₀.re) ∧
      ¬ PoleAt (driven w i T a) z₀)

-- @@ Proof
theorem term_re (a c t : ℝ) (z : ℂ) :
    ((a : ℂ) * Complex.exp (Complex.I * z * (t : ℂ)) *
      Complex.exp (-(Complex.I * ((z.re * c : ℝ) : ℂ)))).re
      = a * (Real.exp (-(z.im * t)) * Real.cos (z.re * t - z.re * c)) := by
  have h1 : (Complex.I * z * (t : ℂ) + -(Complex.I * ((z.re * c : ℝ) : ℂ))).re
      = -(z.im * t) := by
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (Complex.I * z * (t : ℂ) + -(Complex.I * ((z.re * c : ℝ) : ℂ))).im
      = z.re * t - z.re * c := by
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [mul_assoc, ← Complex.exp_add, Complex.re_ofReal_mul, Complex.exp_re, h1, h2]

/-- A train of positive kicks shorter than `π / Re z` has nonzero amplitude at `z`. -/
theorem drive_ne (T : Finset ℝ) (hT : T.Nonempty) (a : ℝ → ℝ) (ha : ∀ t ∈ T, 0 < a t)
    (z : ℂ) (hz : 0 < z.re) (hs : ∀ s ∈ T, ∀ t ∈ T, t - s < Real.pi / z.re) :
    drive T a z ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (T.min' hT + T.max' hT) / 2 := ⟨_, rfl⟩
  have hmm : T.max' hT - T.min' hT < Real.pi / z.re :=
    hs _ (T.min'_mem hT) _ (T.max'_mem hT)
  rw [lt_div_iff₀ hz] at hmm
  have key : (drive T a z * Complex.exp (-(Complex.I * ((z.re * c : ℝ) : ℂ)))).re
      = ∑ t ∈ T, a t * (Real.exp (-(z.im * t)) * Real.cos (z.re * t - z.re * c)) := by
    unfold drive
    rw [Finset.sum_mul, Complex.re_sum]
    exact Finset.sum_congr rfl (fun t _ => term_re (a t) c t z)
  have hpos : 0 < ∑ t ∈ T,
      a t * (Real.exp (-(z.im * t)) * Real.cos (z.re * t - z.re * c)) := by
    refine Finset.sum_pos (fun t ht => ?_) hT
    have hl : T.min' hT ≤ t := T.min'_le t ht
    have hu : t ≤ T.max' hT := T.le_max' t ht
    have h1 : z.re * T.min' hT ≤ z.re * t := mul_le_mul_of_nonneg_left hl hz.le
    have h2 : z.re * t ≤ z.re * T.max' hT := mul_le_mul_of_nonneg_left hu hz.le
    have hcc : z.re * c = (z.re * T.min' hT + z.re * T.max' hT) / 2 := by
      rw [hc]; ring
    have hmm' : z.re * T.max' hT - z.re * T.min' hT < Real.pi := by
      have e : z.re * T.max' hT - z.re * T.min' hT
          = (T.max' hT - T.min' hT) * z.re := by ring
      rw [e]; exact hmm
    have hcos : 0 < Real.cos (z.re * t - z.re * c) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith
      · linarith
    exact mul_pos (ha t ht) (mul_pos (Real.exp_pos _) hcos)
  rw [h0, zero_mul, Complex.zero_re] at key
  linarith

theorem drive_diff (T : Finset ℝ) (a : ℝ → ℝ) : Differentiable ℂ (drive T a) := by
  classical
  have h : ∀ t : ℝ, Differentiable ℂ
      (fun E : ℂ => (a t : ℂ) * Complex.exp (Complex.I * E * (t : ℂ))) := by
    intro t
    fun_prop
  refine Finset.induction_on T ?_ ?_
  · have e : drive ∅ a = fun _ => (0 : ℂ) := by
      funext E
      simp [drive]
    rw [e]
    exact differentiable_const _
  · intro s T' hs ih
    have e : drive (insert s T') a = fun E : ℂ =>
        (a s : ℂ) * Complex.exp (Complex.I * E * (s : ℂ)) + drive T' a E := by
      funext E
      unfold drive
      rw [Finset.sum_insert hs]
    rw [e]
    exact (h s).add ih

/-- A continuous factor that does not vanish at `z₀` keeps a singularity at `z₀`. -/
theorem poleAt_mul (f g : ℂ → ℂ) (z₀ : ℂ) (hc : ContinuousAt f z₀) (h0 : f z₀ ≠ 0)
    (hg : PoleAt g z₀) : PoleAt (fun z => f z * g z) z₀ := by
  intro B ε hε
  have hs : 0 < ‖f z₀‖ := norm_pos_iff.mpr h0
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (‖f z₀‖ / 2) (half_pos hs)
  obtain ⟨z, hz, hB⟩ := hg (2 * |B| / ‖f z₀‖) (min ε δ) (lt_min hε hδ)
  refine ⟨z, lt_of_lt_of_le hz (min_le_left _ _), ?_⟩
  have hdz : dist z z₀ < δ := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hz (min_le_right _ _)
  have h1 : dist (f z) (f z₀) < ‖f z₀‖ / 2 := hd hdz
  rw [dist_eq_norm] at h1
  have h2 : ‖f z₀‖ - ‖f z‖ ≤ ‖f z - f z₀‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have h3 : ‖f z₀‖ / 2 < ‖f z‖ := by linarith
  rw [div_lt_iff₀ hs] at hB
  show B < ‖f z * g z‖
  rw [norm_mul]
  have h4 := le_abs_self B
  have h5 : ‖f z₀‖ / 2 * ‖g z‖ ≤ ‖f z‖ * ‖g z‖ :=
    mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
  nlinarith

/-- Boundedness on some neighbourhood of `z₀`. -/
def LocBdd (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ z in nhds z₀, ‖f z‖ ≤ B

theorem locBdd_not_pole {f : ℂ → ℂ} {z₀ : ℂ} (h : LocBdd f z₀) : ¬ PoleAt f z₀ := by
  intro hp
  obtain ⟨B, hB⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hB
  obtain ⟨z, hz, hlt⟩ := hp B ε hε
  have hz' : dist z z₀ < ε := by
    rw [dist_eq_norm]
    exact hz
  exact absurd (hb hz') (not_le.mpr hlt)

theorem locBdd_add {f g : ℂ → ℂ} {z₀ : ℂ} (hf : LocBdd f z₀) (hg : LocBdd g z₀) :
    LocBdd (fun z => f z + g z) z₀ := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B + C, ?_⟩
  filter_upwards [hB, hC] with z h1 h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem locBdd_cont {f : ℂ → ℂ} {z₀ : ℂ} (hc : ContinuousAt f z₀) : LocBdd f z₀ := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  refine ⟨‖f z₀‖ + 1, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz => ?_⟩⟩
  have h1 : dist (f z) (f z₀) < 1 := hd hz
  rw [dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (f z) (f z₀)
  linarith

/-- A differentiable factor vanishing at `z₀` tames a simple pole term located at `z₀`. -/
theorem locBdd_near (S : ℂ → ℂ) (hS : Differentiable ℂ S) (r z₀ : ℂ) (h0 : S z₀ = 0) :
    LocBdd (fun z => S z * (r / (z - z₀))) z₀ := by
  obtain ⟨C, hC⟩ := (hS z₀).hasFDerivAt.isBigO_sub.bound
  refine ⟨|C| * ‖r‖, ?_⟩
  filter_upwards [hC] with z hz
  have hz' : ‖S z - S z₀‖ ≤ C * ‖z - z₀‖ := hz
  rw [h0, sub_zero] at hz'
  show ‖S z * (r / (z - z₀))‖ ≤ |C| * ‖r‖
  by_cases hzz : z = z₀
  · rw [hzz, h0, zero_mul, norm_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · have hn : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
    rw [norm_mul, norm_div, ← mul_div_assoc, div_le_iff₀ hn]
    calc ‖S z‖ * ‖r‖ ≤ (C * ‖z - z₀‖) * ‖r‖ :=
          mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
      _ ≤ (|C| * ‖z - z₀‖) * ‖r‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)) (norm_nonneg _)
      _ = |C| * ‖r‖ * ‖z - z₀‖ := by ring

/-- A pole term located away from `z₀`, times a continuous factor, is bounded near `z₀`. -/
theorem locBdd_away (S : ℂ → ℂ) (r p z₀ : ℂ) (hS : ContinuousAt S z₀) (hp : p ≠ z₀) :
    LocBdd (fun z => S z * (r / (z - p))) z₀ := by
  obtain ⟨B, hB⟩ := locBdd_cont hS
  have hd : 0 < ‖z₀ - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  have hd2 : 0 < ‖z₀ - p‖ / 2 := half_pos hd
  have hball : ∀ᶠ z in nhds z₀, dist z z₀ < ‖z₀ - p‖ / 2 :=
    Metric.eventually_nhds_iff.mpr ⟨‖z₀ - p‖ / 2, hd2, fun z hz => hz⟩
  refine ⟨|B| * (‖r‖ / (‖z₀ - p‖ / 2)), ?_⟩
  filter_upwards [hB, hball] with z h1 h2
  rw [dist_eq_norm] at h2
  have h3 : ‖z₀ - p‖ ≤ ‖z₀ - z‖ + ‖z - p‖ := by
    have e : z₀ - p = (z₀ - z) + (z - p) := by ring
    rw [e]
    exact norm_add_le _ _
  rw [norm_sub_rev z₀ z] at h3
  have h4 : ‖z₀ - p‖ / 2 ≤ ‖z - p‖ := by linarith
  have hn : 0 < ‖z - p‖ := lt_of_lt_of_le hd2 h4
  have h5 : ‖r‖ / ‖z - p‖ ≤ ‖r‖ / (‖z₀ - p‖ / 2) := by
    rw [div_le_div_iff₀ hn hd2]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg r)
  have h6 : ‖S z‖ ≤ |B| := le_trans h1 (le_abs_self B)
  show ‖S z * (r / (z - p))‖ ≤ |B| * (‖r‖ / (‖z₀ - p‖ / 2))
  rw [norm_mul, norm_div]
  exact mul_le_mul h6 h5 (div_nonneg (norm_nonneg r) (norm_nonneg _)) (abs_nonneg B)

/-- A differentiable factor vanishing at `z₀` tames any simple pole term near `z₀`. -/
theorem locBdd_term (S : ℂ → ℂ) (hS : Differentiable ℂ S) (r p z₀ : ℂ) (h0 : S z₀ = 0) :
    LocBdd (fun z => S z * (r / (z - p))) z₀ := by
  by_cases hp : p = z₀
  · rw [hp]
    exact locBdd_near S hS r z₀ h0
  · exact locBdd_away S r p z₀ (hS z₀).continuousAt hp

theorem locBdd_sum (S : ℂ → ℂ) (hS : Differentiable ℂ S) (z₀ : ℂ) (h0 : S z₀ = 0)
    (L : List Pole) :
    LocBdd (fun z => S z *
      (L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum) z₀ := by
  induction L with
  | nil =>
    refine ⟨0, Filter.Eventually.of_forall (fun z => ?_)⟩
    simp
  | cons q L ih =>
    obtain ⟨B, hB⟩ := locBdd_add (locBdd_term S hS (q.residue : ℂ) q.pos z₀ h0) ih
    refine ⟨B, ?_⟩
    filter_upwards [hB] with z hz
    have e : S z * ((q :: L).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum
        = S z * ((q.residue : ℂ) / (z - q.pos)) +
          S z * (L.map (fun q => (q.residue : ℂ) / (z - q.pos))).sum := by
      rw [List.map_cons, List.sum_cons, mul_add]
    show ‖S z * ((q :: L).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum‖ ≤ B
    rw [e]
    exact hz

theorem locBdd_driven (S : ℂ → ℂ) (hS : Differentiable ℂ S) (z₀ : ℂ) (h0 : S z₀ = 0)
    (w : World) (i : Fin w.n) :
    LocBdd (fun z => S z * energyPropagator w i z) z₀ := by
  obtain ⟨B, hB⟩ := locBdd_add (locBdd_term S hS 1 (w.lightMass i : ℂ) z₀ h0)
    (locBdd_sum S hS z₀ h0 (w.extraPoles i))
  refine ⟨B, ?_⟩
  filter_upwards [hB] with z hz
  have e : S z * energyPropagator w i z
      = S z * (1 / (z - (w.lightMass i : ℂ))) +
        S z * ((w.extraPoles i).map (fun q => (q.residue : ℂ) / (z - q.pos))).sum := by
    unfold energyPropagator
    rw [mul_add]
  show ‖S z * energyPropagator w i z‖ ≤ B
  rw [e]
  exact hz

/-- Strengths of the two hiding kicks: a weak kick at time `0`, then a unit kick. -/
def kickA (z : ℂ) (τ : ℝ) (t : ℝ) : ℝ :=
  if t = 0 then Real.exp (-(z.im * τ)) else 1

/-- Two positive kicks half a period apart cancel exactly at the complex energy `z`. -/
theorem two_kick (z : ℂ) (τ : ℝ) (hτ : z.re * τ = Real.pi) (h0 : τ ≠ 0) :
    drive {0, τ} (kickA z τ) z = 0 := by
  have hx : Complex.I * z * (τ : ℂ)
      = ((-(z.im * τ) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  have he : Complex.exp (Complex.I * z * (τ : ℂ))
      = -((Real.exp (-(z.im * τ)) : ℝ) : ℂ) := by
    rw [hx, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]
    ring
  have k0 : kickA z τ 0 = Real.exp (-(z.im * τ)) := if_pos rfl
  have k1 : kickA z τ τ = 1 := if_neg h0
  unfold drive
  rw [Finset.sum_pair (Ne.symm h0), k0, k1, he, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Complex.ofReal_one]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h i
  obtain ⟨q, hq, hm, _, _, him, hpole, _, _⟩ := h i
  have hre := w.pole_re i q hq
  have hM : 0 < q.pos.re := by
    rw [hre]
    exact w.pole_mass_pos i q hq
  have hlm : w.lightMass i < q.pos.re := by
    rw [hre]
    exact hm
  refine ⟨q.pos, hlm, him, ?_, ?_⟩
  · intro T a hT ha hs
    exact poleAt_mul (drive T a) (energyPropagator w i) q.pos
      (drive_diff T a q.pos).continuousAt (drive_ne T hT a ha q.pos hM hs) hpole
  · have hτ : 0 < Real.pi / q.pos.re := div_pos Real.pi_pos hM
    have hne : q.pos.re ≠ 0 := hM.ne'
    have hmul : q.pos.re * (Real.pi / q.pos.re) = Real.pi := by
      field_simp
    have hz := two_kick q.pos (Real.pi / q.pos.re) hmul hτ.ne'
    refine ⟨{0, Real.pi / q.pos.re}, kickA q.pos (Real.pi / q.pos.re),
      ⟨0, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
    · intro t _
      unfold kickA
      split_ifs
      · exact Real.exp_pos _
      · exact one_pos
    · intro s hs t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with hs | hs <;> rcases ht with ht | ht <;> linarith
    · have hb := locBdd_driven
        (drive {0, Real.pi / q.pos.re} (kickA q.pos (Real.pi / q.pos.re)))
        (drive_diff _ _) q.pos hz w i
      exact locBdd_not_pole hb

theorem plain_energy (i : Fin plainWorld.n) (E : ℂ) :
    energyPropagator plainWorld i E = 1 / (E - 1) := by
  have hm : plainWorld.lightMass i = 1 := rfl
  have he : plainWorld.extraPoles i = [] := rfl
  unfold energyPropagator
  rw [hm, he, List.map_nil, List.sum_nil, add_zero, Complex.ofReal_one]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  have i : Fin plainWorld.n := ⟨0, Nat.one_pos⟩
  obtain ⟨z₀, hm, him, hp, _⟩ := h i
  have h1 : (1 : ℝ) < z₀.re := hm
  have hpole := hp {0} (fun _ => 1) (Finset.singleton_nonempty 0)
    (fun _ _ => one_pos) (by
      intro s hs t ht
      rw [Finset.mem_singleton] at hs ht
      rw [hs, ht, sub_self]
      exact div_pos Real.pi_pos (by linarith))
  have hne : (1 : ℂ) ≠ z₀ := by
    intro h0
    have h2 := congrArg Complex.im h0
    rw [Complex.one_im] at h2
    linarith
  have hf : driven plainWorld i {0} (fun _ => 1)
      = fun z => drive {0} (fun _ => 1) z * (1 / (z - 1)) := by
    funext z
    unfold driven
    rw [plain_energy]
  rw [hf] at hpole
  have c3 : ContinuousAt (drive {0} (fun _ => 1)) z₀ :=
    (drive_diff {0} (fun _ => 1) z₀).continuousAt
  exact locBdd_not_pole (locBdd_away (drive {0} (fun _ => 1)) 1 1 z₀ c3 hne) hpole
