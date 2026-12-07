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
/-- Runaway principle: if the vacuum energy is positive everywhere in field space, then
outside every closed ball there is a field value with lower energy than every point
inside the ball, so the infimum is approached only at infinite field distance. -/
def Result (w : World) : Prop :=
  (∀ q, 0 < w.V q) →
    ∀ (p : Fin w.n → ℝ) (R : ℝ), ∃ q, R < dist q p ∧
      ∀ x ∈ Metric.closedBall p R, w.V q < w.V x

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp
  unfold Hypothesis at hyp
  unfold Result
  intro hpos p R
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨p, by rw [dist_self]; exact hR, ?_⟩
    intro x hx
    have h1 := Metric.mem_closedBall.1 hx
    have h2 := dist_nonneg (x := x) (y := p)
    exfalso
    linarith
  · have hK : IsCompact (Metric.closedBall p R) := isCompact_closedBall p R
    have hne : (Metric.closedBall p R).Nonempty := ⟨p, Metric.mem_closedBall_self hR⟩
    obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hne w.V_smooth.continuous.continuousOn
    have hmin := isMinOn_iff.1 hxmin
    have hlow : ∃ q, w.V q < w.V x := by
      by_contra h
      push_neg at h
      exact hyp ⟨x, Filter.Eventually.of_forall h, hpos x⟩
    obtain ⟨q, hq⟩ := hlow
    refine ⟨q, ?_, fun y hy => lt_of_lt_of_le hq (hmin y hy)⟩
    by_contra hle
    push_neg at hle
    have hqK : q ∈ Metric.closedBall p R := Metric.mem_closedBall.2 hle
    exact absurd (hmin q hqK) (not_le.2 hq)

/-- A positive potential with a stable de Sitter minimum at the origin. -/
def Vex : (Fin 1 → ℝ) → ℝ := fun q => 3 + q 0 * q 0

lemma Vex_fderiv : fderiv ℝ Vex 0 = 0 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (0 : Fin 1 → ℝ)).mul
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (0 : Fin 1 → ℝ))).const_add 3
  have h' : HasFDerivAt Vex (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
    convert h using 1 <;> first | rfl | simp [Vex]
  exact h'.fderiv

lemma Vex_smooth : ContDiff ℝ 2 Vex := by
  unfold Vex
  fun_prop

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := Vex, V_smooth := Vex_smooth, Mpl := 1, Mpl_pos := one_pos,
            φ := fun _ => 0, H := fun _ => 1, φ_smooth := contDiff_const,
            KG := fun t i => by simp [Vex_fderiv],
            friedmann := fun t => by norm_num [Vex] }, ?_⟩
  intro h
  unfold Result at h
  have hpos : ∀ q : Fin 1 → ℝ, 0 < Vex q := by
    intro q
    have := mul_self_nonneg (q 0)
    unfold Vex
    linarith
  obtain ⟨q, _, hq⟩ := h hpos 0 0
  have h1 := hq 0 (Metric.mem_closedBall_self le_rfl)
  change Vex q < Vex 0 at h1
  have h0 := mul_self_nonneg (q (0 : Fin 1))
  simp only [Vex] at h1
  norm_num at h1
  linarith
