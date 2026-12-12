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
/-- The potential is periodic with unit period in every field direction
(axion-like moduli on a torus, fields measured in units of their periods). -/
def AxionPeriodic (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (p + fun i => (k i : ℝ)) = w.V p

/-- Every periodic potential has a global minimum, which is a critical point
with nonpositive vacuum energy. -/
def Result (w : World) : Prop :=
  AxionPeriodic w →
    ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ fderiv ℝ w.V p = 0 ∧ w.V p ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hper
  have hK : IsCompact (Set.Icc (0 : Fin w.n → ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (0 : Fin w.n → ℝ) 1).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (Pi.le_def.mpr fun i => by simp)⟩
  have hcont : Continuous w.V := w.V_smooth.continuous
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hglob : ∀ q, w.V p ≤ w.V q := by
    intro q
    have hrq : (fun i => Int.fract (q i)) + (fun i => ((⌊q i⌋ : ℤ) : ℝ)) = q := by
      funext i
      simp only [Pi.add_apply]
      exact Int.fract_add_floor (q i)
    have hrK : (fun i => Int.fract (q i)) ∈ Set.Icc (0 : Fin w.n → ℝ) 1 := by
      refine Set.mem_Icc.mpr ⟨Pi.le_def.mpr fun i => ?_, Pi.le_def.mpr fun i => ?_⟩
      · show (0 : ℝ) ≤ Int.fract (q i)
        exact Int.fract_nonneg _
      · show Int.fract (q i) ≤ (1 : ℝ)
        exact (Int.fract_lt_one _).le
    calc w.V p ≤ w.V (fun i => Int.fract (q i)) := isMinOn_iff.mp hp _ hrK
      _ = w.V ((fun i => Int.fract (q i)) + fun i => ((⌊q i⌋ : ℤ) : ℝ)) :=
          (hper _ (fun i => ⌊q i⌋)).symm
      _ = w.V q := by rw [hrq]
  have hmin : IsLocalMin w.V p := Filter.Eventually.of_forall hglob
  refine ⟨p, hglob, hmin.fderiv_eq_zero, ?_⟩
  by_contra hpos
  exact hH ⟨p, hmin, not_le.mp hpos⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  obtain ⟨p, -, -, hp⟩ := h (fun _ _ => rfl)
  norm_num at hp
