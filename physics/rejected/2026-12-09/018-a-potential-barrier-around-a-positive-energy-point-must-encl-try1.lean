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
/-- Any positive-energy point of field space fully enclosed by a strictly higher potential
barrier must have a point of non-positive vacuum energy strictly inside the barrier. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r → 0 < w.V c →
    (∀ x ∈ Metric.sphere c r, w.V c < w.V x) →
    ∃ x ∈ Metric.ball c r, w.V x ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH c r hr hc hsph
  have hK : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have hne : (Metric.closedBall c r).Nonempty := ⟨c, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨m, hmK, hmin⟩ := hK.exists_isMinOn hne w.V_smooth.continuous.continuousOn
  have hmc : w.V m ≤ w.V c := isMinOn_iff.mp hmin c (Metric.mem_closedBall_self hr.le)
  have hmb : m ∈ Metric.ball c r := by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hmK
    refine lt_of_le_of_ne hmK (fun heq => ?_)
    have := hsph m (Metric.mem_sphere.mpr heq)
    linarith
  have hloc : IsLocalMin w.V m :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmb)
      (fun y hy => isMinOn_iff.mp hmin y (Metric.ball_subset_closedBall hy))
  refine ⟨m, hmb, ?_⟩
  by_contra hpos
  exact hH ⟨m, hloc, not_le.mp hpos⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have hs : ∀ x ∈ Metric.sphere (0 : Fin 0 → ℝ) 1, False := by
    intro x hx
    rw [Metric.mem_sphere, Subsingleton.elim x 0, dist_self] at hx
    norm_num at hx
  obtain ⟨x, -, hx⟩ := h 0 1 one_pos (by show (0:ℝ) < 3; norm_num)
    (fun x hx => (hs x hx).elim)
  exact absurd hx (by show ¬ ((3:ℝ) ≤ 0); norm_num)
