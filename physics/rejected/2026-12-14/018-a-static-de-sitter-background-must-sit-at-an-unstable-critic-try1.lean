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
/-- The background is an eternally static universe with nonzero expansion rate. -/
def StaticDeSitter (w : World) : Prop :=
  (∀ t, w.φ t = w.φ 0) ∧ w.H 0 ≠ 0

/-- A static accelerating background sits at a critical point of `V` that is not a
local minimum (a saddle or maximum, hence unstable). -/
def Result (w : World) : Prop :=
  StaticDeSitter w →
    (∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0) ∧ ¬ IsLocalMin w.V (w.φ 0)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp hst
  obtain ⟨hstat, hH⟩ := hst
  have hconst : ∀ i, (fun s => w.φ s i) = fun _ => w.φ 0 i := by
    intro i
    funext s
    rw [hstat s]
  have hd : ∀ i, deriv (fun s => w.φ s i) = fun _ => (0 : ℝ) := by
    intro i
    rw [hconst i]
    funext t
    simp
  have crit : ∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0 := by
    intro i
    simpa [hd i] using w.KG 0 i
  have hF := w.friedmann 0
  have hs : (∑ i, (deriv (fun s => w.φ s i) 0) ^ 2) = 0 := by
    simp [hd]
  rw [hs, zero_div, zero_add] at hF
  have hM : 0 < w.Mpl ^ 2 := pow_pos w.Mpl_pos 2
  have hH2 : 0 < w.H 0 ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hH))
  have hpos : 0 < 3 * w.Mpl ^ 2 * w.H 0 ^ 2 :=
    mul_pos (mul_pos (by norm_num) hM) hH2
  have hV : 0 < w.V (w.φ 0) := by
    rw [← hF]
    exact hpos
  exact ⟨crit, fun hmin => hyp ⟨w.φ 0, hmin, hV⟩⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have h2 := (h ⟨fun _ => rfl, by norm_num⟩).2
  exact h2 isLocalMin_const
