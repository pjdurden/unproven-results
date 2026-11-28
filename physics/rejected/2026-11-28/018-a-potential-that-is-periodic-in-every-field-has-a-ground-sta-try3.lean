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
/-- Axion-landscape ground state: if the potential is invariant under integer shifts of all
fields (compact toroidal field space), then it has a global minimum, and the vacuum energy
there is non-positive. -/
def Result (w : World) : Prop :=
  (∀ (x : Fin w.n → ℝ) (m : Fin w.n → ℤ), w.V (x + fun i => (m i : ℝ)) = w.V x) →
    ∃ p : Fin w.n → ℝ, (∀ x, w.V p ≤ w.V x) ∧ w.V p ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw hper
  have hcont : Continuous w.V := w.V_smooth.continuous
  have hKc : IsCompact (Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKne : (Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) 1)).Nonempty :=
    ⟨0, fun i _ => by simp⟩
  obtain ⟨p, -, hp⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  have hglob : ∀ x, w.V p ≤ w.V x := by
    intro x
    have hmem : (fun i => Int.fract (x i)) ∈
        Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) 1) :=
      fun i _ => Set.mem_Icc.mpr ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hfx : w.V x = w.V (fun i => Int.fract (x i)) := by
      have h1 := hper (fun i => Int.fract (x i)) (fun i => ⌊x i⌋)
      rw [← h1]
      congr 1
      funext i
      simp only [Pi.add_apply, Int.fract_add_floor]
    rw [hfx]
    exact isMinOn_iff.mp hp _ hmem
  refine ⟨p, hglob, ?_⟩
  by_contra h
  push_neg at h
  exact hw ⟨p, Filter.Eventually.of_forall hglob, h⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨p, -, hp⟩ := h (fun _ _ => rfl)
  norm_num at hp
