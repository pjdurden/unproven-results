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
/-- If the potential is positive everywhere, then (1) from every field value `p`, at every
distance `R > 0`, there is a field value exactly `R` away with strictly lower energy, and
(2) at every time, at every distance `R > 0` from the current field value, there is a field
value whose potential lies strictly below the current energy density `3 Mpl² H²`. -/
def Result (w : World) : Prop :=
  (∀ x, 0 < w.V x) →
    (∀ (p : Fin w.n → ℝ) (R : ℝ), 0 < R →
        ∃ q : Fin w.n → ℝ, dist q p = R ∧ w.V q < w.V p) ∧
    (∀ (t R : ℝ), 0 < R →
        ∃ q : Fin w.n → ℝ, dist q (w.φ t) = R ∧ w.V q < 3 * w.Mpl ^ 2 * w.H t ^ 2)

-- @@ Proof
lemma key (w : World) (hH : Hypothesis w) (hpos : ∀ x, 0 < w.V x)
    (p : Fin w.n → ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ q : Fin w.n → ℝ, dist q p = R ∧ w.V q < w.V p := by
  have hcont : Continuous w.V := w.V_smooth.continuous
  have hK : IsCompact (Metric.closedBall p R) := isCompact_closedBall p R
  have hne : (Metric.closedBall p R).Nonempty := ⟨p, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨q, hqK, hqmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hqp : w.V q ≤ w.V p := isMinOn_iff.mp hqmin p (Metric.mem_closedBall_self hR.le)
  rw [Metric.mem_closedBall] at hqK
  rcases lt_or_eq_of_le hqK with hlt | heq
  · exfalso
    apply hH
    refine ⟨q, ?_, hpos q⟩
    have hball : Metric.ball p R ∈ nhds q :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball]; exact hlt)
    have hs : Metric.closedBall p R ∈ nhds q :=
      Filter.mem_of_superset hball Metric.ball_subset_closedBall
    exact hqmin.isLocalMin hs
  · refine ⟨q, heq, ?_⟩
    rcases lt_or_eq_of_le hqp with h | h
    · exact h
    · exfalso
      apply hH
      refine ⟨p, ?_, hpos p⟩
      have hpmin : IsMinOn w.V (Metric.closedBall p R) p :=
        isMinOn_iff.mpr (fun x hx => by rw [← h]; exact isMinOn_iff.mp hqmin x hx)
      exact hpmin.isLocalMin (Metric.closedBall_mem_nhds p hR)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hpos
  refine ⟨fun p R hR => key w hH hpos p R hR, fun t R hR => ?_⟩
  obtain ⟨q, hq, hlt⟩ := key w hH hpos (w.φ t) R hR
  refine ⟨q, hq, lt_of_lt_of_le hlt ?_⟩
  have h1 := w.friedmann t
  have h2 : 0 ≤ (∑ i, (deriv (fun s => w.φ s i) t) ^ 2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ _ => by simp,
            friedmann := fun _ => by simp <;> norm_num }, ?_⟩
  intro h
  obtain ⟨q, _, hq⟩ := (h (fun _ => by norm_num)).1 0 1 one_pos
  norm_num at hq
