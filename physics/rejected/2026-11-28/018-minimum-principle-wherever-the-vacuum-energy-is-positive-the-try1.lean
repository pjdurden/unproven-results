-- @@ Hyp
/-!
Swampland de Sitter conjecture (Obied–Ooguri–Spodyneiko–Vafa 2018), qualitative form.

A `World` is the low-energy effective field theory (EFT) of a theory of quantum gravity:
`n` real scalar fields with a flat field-space metric, a scalar potential `V` (in Planck
units with reduced Planck mass `Mpl`), minimally coupled to Einstein gravity in a flat
FRW universe. The fields also record one cosmological background solution `φ(t), H(t)`.
These fields satisfy the Klein–Gordon equations and the Friedmann constraint.
They are modelling assumptions only. They say nothing about de Sitter vacua.

The hypothesis says there is no metastable de Sitter vacuum: no point of field space is a
local minimum of `V` with strictly positive vacuum energy. Any positive potential energy
must therefore roll.
-/

/-- Low-energy EFT of a quantum-gravity theory: scalar fields plus gravity, together with
one FRW background solution. -/
structure World : Type where
  /-- number of real scalar fields (moduli) -/
  n : ℕ
  /-- scalar potential on field space `ℝⁿ` (flat metric) -/
  V : (Fin n → ℝ) → ℝ
  V_smooth : ContDiff ℝ 2 V
  /-- reduced Planck mass -/
  Mpl : ℝ
  Mpl_pos : 0 < Mpl
  /-- a homogeneous cosmological field trajectory -/
  φ : ℝ → Fin n → ℝ
  /-- Hubble rate along that trajectory -/
  H : ℝ → ℝ
  φ_smooth : ContDiff ℝ 2 φ
  /-- Klein–Gordon equations in FRW: `φᵢ'' + 3 H φᵢ' + ∂ᵢV(φ) = 0` -/
  KG : ∀ t (i : Fin n),
    deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
      + fderiv ℝ V (φ t) (Pi.single i 1) = 0
  /-- Friedmann constraint: `3 Mpl² H² = ½ |φ'|² + V(φ)` -/
  friedmann : ∀ t,
    3 * Mpl ^ 2 * H t ^ 2 = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t)

/-- No metastable de Sitter vacuum: no local minimum of the potential has positive
vacuum energy. -/
def Hypothesis (w : World) : Prop :=
  ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 0, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 0,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨p, _, hp⟩
  simp at hp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  simp only [Hypothesis, not_not]
  exact ⟨0, isLocalMin_const, by norm_num⟩

-- @@ Stmt
/-- Minimum principle for positive potentials: on every closed ball of field space on which
the vacuum energy is positive, the minimum of `V` over the ball is attained on its boundary
sphere. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ x ∈ Metric.closedBall c r, 0 < w.V x) →
    ∃ y ∈ Metric.sphere c r, ∀ x ∈ Metric.closedBall c r, w.V y ≤ w.V x

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro c r hr hpos
  -- step 1: continuity
  have hcont : Continuous w.V := w.V_smooth.continuous
  -- step 2: compactness and extreme value theorem
  have hK : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have hne : (Metric.closedBall c r).Nonempty := ⟨c, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨y, ?_, isMinOn_iff.mp hmin⟩
  -- step 3: if not on the sphere, the minimizer is interior
  by_contra hns
  have hd : dist y c < r :=
    lt_of_le_of_ne (Metric.mem_closedBall.mp hy) (fun h => hns (Metric.mem_sphere.mpr h))
  -- step 4: interior minimum is a local minimum
  have hnhds : Metric.closedBall c r ∈ nhds y :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hd))
      Metric.ball_subset_closedBall
  -- step 5: a positive local minimum is a metastable de Sitter vacuum
  exact hH ⟨y, hmin.isLocalMin hnhds, hpos y hy⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨y, hy, _⟩ := h 0 1 one_pos (fun _ _ => show (0:ℝ) < 3 by norm_num)
  have hdist : dist y 0 = 1 := Metric.mem_sphere.mp hy
  have hy0 : y = 0 := funext (fun i => i.elim0)
  rw [hy0, dist_self] at hdist
  norm_num at hdist
