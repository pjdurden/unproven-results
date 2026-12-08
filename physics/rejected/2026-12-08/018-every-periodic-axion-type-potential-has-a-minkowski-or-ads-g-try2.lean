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
/-- In any World, a potential periodic under the lattice `L ℤⁿ` has a global minimum that
is a critical point (a vacuum) with non-positive energy. -/
def Result (w : World) : Prop :=
  ∀ L : ℝ, 0 < L →
    (∀ (p : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (p + fun i => L * (k i : ℝ)) = w.V p) →
    ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ fderiv ℝ w.V p = 0 ∧ w.V p ≤ 0

-- @@ Proof
lemma reduce (w : World) (L : ℝ) (hL : 0 < L)
    (hper : ∀ (p : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (p + fun i => L * (k i : ℝ)) = w.V p)
    (x : Fin w.n → ℝ) :
    ∃ y ∈ Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) L), w.V y = w.V x := by
  refine ⟨fun i => x i - L * (⌊x i / L⌋ : ℝ), ?_, ?_⟩
  · rw [Set.mem_univ_pi]
    intro i
    have h1 := Int.floor_le (x i / L)
    have h2 := Int.lt_floor_add_one (x i / L)
    have e : L * (x i / L) = x i := by field_simp
    have a1 : L * (⌊x i / L⌋ : ℝ) ≤ L * (x i / L) := mul_le_mul_of_nonneg_left h1 hL.le
    have a2 : L * (x i / L) < L * ((⌊x i / L⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hL
    rw [mul_add, mul_one] at a2
    simp only [Set.mem_Icc]
    constructor <;> linarith
  · have hx := hper (fun i => x i - L * (⌊x i / L⌋ : ℝ)) (fun i => ⌊x i / L⌋)
    refine hx.symm.trans (congrArg w.V ?_)
    funext i
    simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH L hL hper
  have hcont : Continuous w.V := w.V_smooth.continuous
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) L)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hne : (Set.pi Set.univ (fun _ : Fin w.n => Set.Icc (0:ℝ) L)).Nonempty :=
    ⟨0, Set.mem_univ_pi.mpr (fun i => by simp [hL.le])⟩
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hglob : ∀ q, w.V p ≤ w.V q := by
    intro q
    obtain ⟨y, hy, hyq⟩ := reduce w L hL hper q
    rw [← hyq]
    exact isMinOn_iff.mp hp y hy
  have hloc : IsLocalMin w.V p := Filter.Eventually.of_forall hglob
  refine ⟨p, hglob, hloc.fderiv_eq_zero, ?_⟩
  by_contra h
  exact hH ⟨p, hloc, not_le.mp h⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  obtain ⟨p, -, -, hp⟩ := h 1 one_pos (fun _ _ => rfl)
  norm_num at hp
