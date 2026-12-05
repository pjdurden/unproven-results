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
/-- If the vacuum energy is positive at every point of field space, then from any field
value `x₀` there are field values arbitrarily far away (beyond any radius `R`) whose
energy does not exceed that at `x₀`: a positive potential must have a runaway valley to
infinite field distance. -/
def Result (w : World) : Prop :=
  (∀ x, 0 < w.V x) →
  ∀ (x₀ : Fin w.n → ℝ) (R : ℝ), ∃ y : Fin w.n → ℝ, R < ‖y‖ ∧ w.V y ≤ w.V x₀

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp hpos x₀ R
  by_contra hcon
  push_neg at hcon
  have hcont : Continuous w.V := w.V_smooth.continuous
  obtain ⟨R', hR1, hR2⟩ : ∃ R' : ℝ, R ≤ R' ∧ ‖x₀‖ ≤ R' :=
    ⟨max R ‖x₀‖, le_max_left _ _, le_max_right _ _⟩
  have hK : IsCompact (Metric.closedBall (0 : Fin w.n → ℝ) R') := isCompact_closedBall 0 R'
  have hx₀K : x₀ ∈ Metric.closedBall (0 : Fin w.n → ℝ) R' := by
    first
      | exact mem_closedBall_zero_iff.mpr hR2
      | simpa [Metric.mem_closedBall, dist_eq_norm] using hR2
  obtain ⟨p, _hpK, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀K⟩ hcont.continuousOn
  have hminK : ∀ y ∈ Metric.closedBall (0 : Fin w.n → ℝ) R', w.V p ≤ w.V y := by
    intro y hy
    first
      | exact isMinOn_iff.mp hmin y hy
      | exact hmin hy
  have hglob : ∀ y, w.V p ≤ w.V y := by
    intro y
    by_cases hy : ‖y‖ ≤ R'
    · apply hminK y
      first
        | exact mem_closedBall_zero_iff.mpr hy
        | simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    · push_neg at hy
      have h1 : R < ‖y‖ := lt_of_le_of_lt hR1 hy
      exact le_trans (hminK x₀ hx₀K) (le_of_lt (hcon y h1))
  have hloc : IsLocalMin w.V p := by
    first
      | exact Filter.Eventually.of_forall hglob
      | exact Filter.univ_mem' hglob
  exact hyp ⟨p, hloc, hpos p⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  obtain ⟨y, hy, _⟩ := h (fun _ => by show (0:ℝ) < 3; norm_num) 0 0
  have hy0 : y = 0 := funext (fun i => i.elim0)
  rw [hy0, norm_zero] at hy
  exact absurd hy (lt_irrefl _)
