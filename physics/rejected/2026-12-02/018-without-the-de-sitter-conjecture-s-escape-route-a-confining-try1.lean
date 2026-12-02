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
/-- The potential is confining: it grows without bound at large field values. -/
def Confining (w : World) : Prop :=
  Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop

/-- A confining potential must reach non-positive vacuum energy somewhere, and a world with
no scalar fields has vanishing Hubble rate at all times. -/
def Result (w : World) : Prop :=
  (Confining w → ∃ p : Fin w.n → ℝ, w.V p ≤ 0) ∧ (w.n = 0 → ∀ t, w.H t = 0)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  refine ⟨?_, ?_⟩
  · intro hconf
    obtain ⟨p, hp⟩ := w.V_smooth.continuous.exists_forall_le hconf
    by_contra h
    push_neg at h
    exact hH ⟨p, Filter.Eventually.of_forall (fun y => hp y), h p⟩
  · intro hn t
    have hE : IsEmpty (Fin w.n) := by rw [hn]; infer_instance
    have hsub : ∀ x y : Fin w.n → ℝ, x = y := fun x y => funext fun i => isEmptyElim i
    let p : Fin w.n → ℝ := fun _ => 0
    have hmin : IsLocalMin w.V p :=
      Filter.Eventually.of_forall (fun y => le_of_eq (congrArg w.V (hsub p y)))
    have hV : w.V p ≤ 0 := by
      by_contra h
      push_neg at h
      exact hH ⟨p, hmin, h⟩
    have hF := w.friedmann t
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, zero_add] at hF
    rw [hsub (w.φ t) p] at hF
    have hM : 0 < 3 * w.Mpl ^ 2 := by have := w.Mpl_pos; positivity
    have h2 : w.H t ^ 2 ≤ 0 := by nlinarith [hF, hV, hM, sq_nonneg (w.H t)]
    have h3 : w.H t ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).mp h3

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨_, h⟩
  have := h rfl 0
  norm_num at this
