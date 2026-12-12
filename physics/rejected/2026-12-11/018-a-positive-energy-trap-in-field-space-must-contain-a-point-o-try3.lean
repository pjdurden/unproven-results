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
/-- A positive-energy trap is impossible: if a field-space point lies strictly below the
entire boundary of a (sup-norm) box around it, then somewhere in the box the vacuum energy
is non-positive (Minkowski or AdS). -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ q : Fin w.n → ℝ, dist q p = r → w.V p < w.V q) →
    ∃ q : Fin w.n → ℝ, dist q p ≤ r ∧ w.V q ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hw' : ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p := hw
  unfold Result
  intro p r hr hwall
  have hcont : Continuous w.V := w.V_smooth.continuous
  have hK : IsCompact (Metric.closedBall p r) := isCompact_closedBall p r
  have hpK : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  obtain ⟨q, hqK, hqmin⟩ := hK.exists_isMinOn ⟨p, hpK⟩ hcont.continuousOn
  refine ⟨q, Metric.mem_closedBall.mp hqK, ?_⟩
  by_contra hpos
  push_neg at hpos
  have hqp : dist q p < r := by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hqK) with h | h
    · exact h
    · exfalso
      have h1 := hwall q h
      have h2 : w.V q ≤ w.V p := isMinOn_iff.mp hqmin p hpK
      linarith
  have hnhds : Metric.closedBall p r ∈ nhds q :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hqp))
      Metric.ball_subset_closedBall
  exact hw' ⟨q, hqmin.isLocalMin hnhds, hpos⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨q, _, hq⟩ := h (fun _ => 0) 1 one_pos (fun q hq => by
    have hq0 : q = (fun _ => 0) := funext fun i => i.elim0
    rw [hq0, dist_self] at hq
    exact absurd hq (by norm_num))
  norm_num at hq
