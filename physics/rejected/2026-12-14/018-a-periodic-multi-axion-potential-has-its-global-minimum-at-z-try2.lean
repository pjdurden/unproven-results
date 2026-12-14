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
/-- The potential is periodic on field space with a common period `L > 0`: it is invariant
under shifting the fields by any integer multiple of `L` in every direction (a multi-axion
potential on a torus). -/
def AxionPeriodic (w : World) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ (x : Fin w.n → ℝ) (k : Fin w.n → ℤ),
    w.V (fun i => x i + L * (k i : ℝ)) = w.V x

/-- A periodic potential has a global minimum, and its vacuum energy there is non-positive
(the true vacuum is Minkowski or anti-de Sitter). -/
def Result (w : World) : Prop :=
  AxionPeriodic w → ∃ p : Fin w.n → ℝ, (∀ x, w.V p ≤ w.V x) ∧ w.V p ≤ 0

-- @@ Proof
lemma reduce_mem (L : ℝ) (hL : 0 < L) (x : ℝ) :
    x + L * ((-⌊x / L⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) L := by
  have hx : L * (x / L) = x := by field_simp
  have h1 : ((⌊x / L⌋ : ℤ) : ℝ) ≤ x / L := Int.floor_le _
  have h2 : x / L < ((⌊x / L⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : L * ((⌊x / L⌋ : ℤ) : ℝ) ≤ L * (x / L) := mul_le_mul_of_nonneg_left h1 hL.le
  have h4 : L * (x / L) < L * (((⌊x / L⌋ : ℤ) : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hL
  push_cast
  rw [Set.mem_Icc]
  constructor
  · nlinarith [h3, h4, hx]
  · nlinarith [h3, h4, hx]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hper
  obtain ⟨L, hL, hinv⟩ := hper
  have hBc : IsCompact (Set.Icc (0 : Fin w.n → ℝ) (fun _ => L)) := isCompact_Icc
  have hBne : (Set.Icc (0 : Fin w.n → ℝ) (fun _ => L)).Nonempty :=
    Set.nonempty_Icc.mpr (Pi.le_def.mpr fun _ => hL.le)
  obtain ⟨p, _, hpmin⟩ := hBc.exists_isMinOn hBne w.V_smooth.continuous.continuousOn
  have hglob : ∀ x, w.V p ≤ w.V x := by
    intro x
    have hy : (fun i => x i + L * ((-⌊x i / L⌋ : ℤ) : ℝ))
        ∈ Set.Icc (0 : Fin w.n → ℝ) (fun _ => L) := by
      rw [Set.mem_Icc]
      exact ⟨Pi.le_def.mpr fun i => (reduce_mem L hL (x i)).1,
        Pi.le_def.mpr fun i => (reduce_mem L hL (x i)).2⟩
    have h2 := hinv x (fun i => -⌊x i / L⌋)
    exact le_of_le_of_eq (isMinOn_iff.mp hpmin _ hy) h2
  refine ⟨p, hglob, ?_⟩
  by_contra hneg
  exact hH ⟨p, (isMinOn_univ_iff.mpr hglob).isLocalMin Filter.univ_mem, not_le.mp hneg⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  unfold Result AxionPeriodic at h
  obtain ⟨p, _, hp⟩ := h ⟨1, one_pos, fun _ _ => rfl⟩
  norm_num at hp
