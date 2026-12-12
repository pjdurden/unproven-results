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
/-- The potential is confining: it grows without bound in every direction of field space. -/
def Confining (w : World) : Prop :=
  Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop

/-- A confining potential has a global vacuum, and its energy is non-positive
(AdS or Minkowski, never de Sitter). -/
def Result (w : World) : Prop :=
  Confining w → ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ w.V p ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hc
  obtain ⟨p, hp⟩ := w.V_smooth.continuous.exists_forall_le hc
  refine ⟨p, hp, ?_⟩
  by_contra hpos
  push_neg at hpos
  exact hH ⟨p, Filter.Eventually.of_forall hp, hpos⟩

/-- Pure cosmological constant world: no scalars, `V ≡ 3`, `H ≡ 1`. -/
def lambdaWorld : World :=
  { n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
    Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
    φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
    friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lambdaWorld, fun h => ?_⟩
  have hc : Confining lambdaWorld := by
    haveI : CompactSpace (Fin 0 → ℝ) :=
      ⟨Set.subsingleton_of_subsingleton.isCompact⟩
    show Filter.Tendsto (fun _ : Fin 0 → ℝ => (3:ℝ))
      (Filter.cocompact (Fin 0 → ℝ)) Filter.atTop
    rw [Filter.cocompact_eq_bot]
    exact Filter.tendsto_bot
  obtain ⟨p, -, hp⟩ := h hc
  have h3 : lambdaWorld.V p = 3 := rfl
  linarith
