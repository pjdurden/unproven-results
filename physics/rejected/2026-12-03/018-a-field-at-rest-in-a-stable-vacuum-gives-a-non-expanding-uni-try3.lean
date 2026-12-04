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
/-- If at time `t` the background fields are at rest at a local minimum of the potential,
then the universe is momentarily non-expanding, the vacuum energy there vanishes, and the
fields have zero acceleration. -/
def Result (w : World) : Prop :=
  ∀ t : ℝ, IsLocalMin w.V (w.φ t) → (∀ i, deriv (fun s => w.φ s i) t = 0) →
    w.H t = 0 ∧ w.V (w.φ t) = 0 ∧ ∀ i, deriv (deriv (fun s => w.φ s i)) t = 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw t hmin hrest
  -- Step 1: kinetic term vanishes
  have hF := w.friedmann t
  rw [Finset.sum_eq_zero (fun i _ => by rw [hrest i]; ring)] at hF
  -- Step 2: Friedmann forces V ≥ 0
  have hsq : 0 ≤ 3 * w.Mpl ^ 2 * w.H t ^ 2 := by positivity
  have hVnn : 0 ≤ w.V (w.φ t) := by linarith
  -- Step 3: hypothesis forces V ≤ 0 at a local minimum
  have hVle : w.V (w.φ t) ≤ 0 := by
    by_contra h
    push_neg at h
    exact hw ⟨w.φ t, hmin, h⟩
  -- Step 4: V = 0
  have hV0 : w.V (w.φ t) = 0 := le_antisymm hVle hVnn
  -- Step 5: H = 0
  have hprod : (3 * w.Mpl ^ 2) * w.H t ^ 2 = 0 := by linarith
  have hM : 3 * w.Mpl ^ 2 ≠ 0 := by
    have := w.Mpl_pos
    positivity
  have hH : w.H t = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp
    ((mul_eq_zero.mp hprod).resolve_left hM)
  -- Step 6: zero gradient and Klein–Gordon give zero acceleration
  have hgrad : fderiv ℝ w.V (w.φ t) = 0 := hmin.fderiv_eq_zero
  refine ⟨hH, hV0, fun i => ?_⟩
  have hKG := w.KG t i
  rw [hgrad, hrest i] at hKG
  simpa using hKG

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have h1 := (h 0 isLocalMin_const (fun i => i.elim0)).1
  norm_num at h1
