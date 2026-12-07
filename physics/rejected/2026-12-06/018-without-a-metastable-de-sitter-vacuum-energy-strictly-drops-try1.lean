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
/-- Strict minimum principle in positive-energy regions: on every closed ball where the
potential is positive, some point of the boundary sphere has strictly lower energy than
the centre. -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r → (∀ q ∈ Metric.closedBall p r, 0 < w.V q) →
    ∃ q, dist q p = r ∧ w.V q < w.V p

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH p r hr hpos
  by_contra hcon
  push_neg at hcon
  have hc : ContinuousOn w.V (Metric.closedBall p r) := w.V_smooth.continuous.continuousOn
  obtain ⟨m, hm, hmin⟩ :=
    (isCompact_closedBall p r).exists_isMinOn ⟨p, Metric.mem_closedBall_self hr.le⟩ hc
  have hmle : dist m p ≤ r := Metric.mem_closedBall.mp hm
  rcases hmle.lt_or_eq with hlt | heq
  · apply hH
    refine ⟨m, hmin.isLocalMin ?_, hpos m hm⟩
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt))
      Metric.ball_subset_closedBall
  · have hpm : IsMinOn w.V (Metric.closedBall p r) p := by
      apply isMinOn_iff.mpr
      intro q hq
      exact le_trans (hcon m heq) (isMinOn_iff.mp hmin q hq)
    apply hH
    refine ⟨p, hpm.isLocalMin ?_, hpos p (Metric.mem_closedBall_self hr.le)⟩
    exact Metric.closedBall_mem_nhds p hr

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  obtain ⟨q, hq, _⟩ := h 0 1 one_pos (fun _ _ => by show (0:ℝ) < 3; norm_num)
  have : q = 0 := Subsingleton.elim q 0
  subst this
  simp at hq

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w hR ⟨p, hmin, hp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨q, hq, hlt⟩ := hR p (ε / 2) (half_pos hε) (fun q hq =>
    lt_of_lt_of_le hp
      (hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (half_lt_self hε))))
  exact absurd (hball (by rw [hq]; exact half_lt_self hε)) (not_le.mpr hlt)
