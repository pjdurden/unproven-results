-- @@ Hyp
/-
Model (natural units, energies in GeV).
Dvali's species bound: if `N` species couple to gravity, the true scale of
quantum gravity `Λ` satisfies `Λ^2 * N = M_P^2`, with `M_P` the observed Planck
mass (about 1.22e19 GeV). Black holes of mass near `Λ` are the smallest
semiclassical ones, so `Λ` is also the threshold for forming microscopic black holes.
These are modelling assumptions. The value of `N` is not fixed here.

Wild claim (Dvali–Redi): `N` is roughly 1e32, meaning within one order of
magnitude. Together with the species bound, this puts `Λ` near 1 TeV.
-/

structure World : Type where
  /-- observed (reduced-by-nothing) Planck mass, in GeV -/
  planckMass : ℝ
  /-- number of particle species that couple to gravity -/
  numSpecies : ℕ
  /-- true cutoff scale of quantum gravity, in GeV -/
  cutoff : ℝ
  /-- smallest energy at which microscopic black holes form, in GeV -/
  bhThreshold : ℝ
  planck_val : planckMass = 122 * 10 ^ 17
  species_pos : 0 < numSpecies
  cutoff_pos : 0 < cutoff
  /-- species bound: gravity's strength is shared among `N` species -/
  species_bound : cutoff ^ 2 * (numSpecies : ℝ) = planckMass ^ 2
  /-- microscopic black holes form at the quantum-gravity cutoff -/
  bh_at_cutoff : bhThreshold = cutoff

/-- The wild claim: roughly 1e32 gravitationally coupled species exist. -/
def Hypothesis (w : World) : Prop :=
  (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ) ∧ (w.numSpecies : ℝ) ≤ (10 : ℝ) ^ 33

/-- A world with `N` species. Its cutoff is fixed by the species bound. -/
def mkWorld (N : ℕ) (hN : 0 < N) : World where
  planckMass := 122 * 10 ^ 17
  numSpecies := N
  cutoff := (122 * 10 ^ 17 : ℝ) / Real.sqrt (N : ℝ)
  bhThreshold := (122 * 10 ^ 17 : ℝ) / Real.sqrt (N : ℝ)
  planck_val := rfl
  species_pos := hN
  cutoff_pos := by
    have hs : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hN)
    exact div_pos (by norm_num) hs
  species_bound := by
    have h : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_pow, Real.sq_sqrt h]
    field_simp
  bh_at_cutoff := rfl

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨mkWorld (10 ^ 32) (by norm_num), ?_⟩
  dsimp only [Hypothesis, mkWorld]
  push_cast
  constructor <;> norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  dsimp only [Hypothesis, mkWorld]
  push_cast
  norm_num

-- @@ Stmt
/-- Conversion factor from GeV to kilograms. -/
def gevToKg : ℝ := 178266 / 10 ^ 32

/-- Mass (in GeV) of a 4D general-relativity black hole whose Schwarzschild radius
`2 M / M_P^2` equals the cutoff length `1 / Λ`. -/
def cutoffBlackHoleMass (w : World) : ℝ := w.planckMass ^ 2 / (2 * w.cutoff)

/-- A black hole as small as the quantum-gravity cutoff length weighs between
3e7 and 4e8 kg, and is at least 1e30 times heavier than the assumed black-hole threshold. -/
def Result (w : World) : Prop :=
  3 * 10 ^ 7 ≤ cutoffBlackHoleMass w * gevToKg ∧
  cutoffBlackHoleMass w * gevToKg ≤ 4 * 10 ^ 8 ∧
  10 ^ 30 * w.bhThreshold ≤ cutoffBlackHoleMass w

-- @@ Proof
lemma key (w : World) :
    cutoffBlackHoleMass w = w.cutoff * (w.numSpecies : ℝ) / 2 := by
  unfold cutoffBlackHoleMass
  have hc := w.cutoff_pos
  rw [← w.species_bound, div_eq_iff (mul_pos two_pos hc).ne']
  ring

lemma mass_window (m N : ℝ) (h0 : 0 ≤ m)
    (hsq : m ^ 2 = (122 * 10 ^ 17) ^ 2 * N * (178266 / 10 ^ 32) ^ 2 / 4)
    (h1 : (10 : ℝ) ^ 31 ≤ N) (h2 : N ≤ (10 : ℝ) ^ 33) :
    3 * 10 ^ 7 ≤ m ∧ m ≤ 4 * 10 ^ 8 := by
  constructor
  · nlinarith [sq_nonneg m, h0]
  · nlinarith [sq_nonneg m, h0]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨h1, h2⟩
  have hc := w.cutoff_pos
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hM := key w
  have hN0 : (0 : ℝ) ≤ (w.numSpecies : ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ cutoffBlackHoleMass w * gevToKg := by
    rw [hM]
    exact mul_nonneg (div_nonneg (mul_nonneg hc.le hN0) (by norm_num))
      (by unfold gevToKg; norm_num)
  have hsq : (cutoffBlackHoleMass w * gevToKg) ^ 2
      = (122 * 10 ^ 17) ^ 2 * (w.numSpecies : ℝ) * (178266 / 10 ^ 32) ^ 2 / 4 := by
    rw [hM]
    unfold gevToKg
    linear_combination ((w.numSpecies : ℝ) * (178266 / 10 ^ 32 : ℝ) ^ 2 / 4) * hb
  obtain ⟨hlo, hhi⟩ := mass_window _ _ hm0 hsq h1 h2
  refine ⟨hlo, hhi, ?_⟩
  rw [w.bh_at_cutoff, hM]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro ⟨h, _, _⟩
  rw [key] at h
  simp only [mkWorld, gevToKg, Nat.cast_one, Real.sqrt_one, div_one] at h
  norm_num at h
