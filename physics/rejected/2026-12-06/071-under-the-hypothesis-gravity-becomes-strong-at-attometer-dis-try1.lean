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
/-- ħc in GeV·metre (≈ 1.973e-16). -/
def hbarC : ℝ := 1973 / 10 ^ 19

/-- The length at which gravity becomes strong (ħc divided by the black-hole
threshold) lies strictly between 1e-20 m and 1e-18 m. -/
def Result (w : World) : Prop :=
  1 / (10 : ℝ) ^ 20 < hbarC / w.bhThreshold ∧ hbarC / w.bhThreshold < 1 / (10 : ℝ) ^ 18

-- @@ Proof
theorem cutoff_window (w : World) (h : Hypothesis w) :
    (1973 : ℝ) / 10 < w.cutoff ∧ w.cutoff < 19730 := by
  obtain ⟨h1, h2⟩ := h
  have hc := w.cutoff_pos
  have hs := w.species_bound
  rw [w.planck_val] at hs
  have hlow : w.cutoff ^ 2 * (10 : ℝ) ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hhigh : w.cutoff ^ 2 * (w.numSpecies : ℝ) ≤ w.cutoff ^ 2 * (10 : ℝ) ^ 33 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [hs] at hlow hhigh
  constructor
  · by_contra hne
    push_neg at hne
    have hsq : w.cutoff ^ 2 ≤ ((1973 : ℝ) / 10) ^ 2 := by nlinarith
    nlinarith
  · by_contra hne
    push_neg at hne
    have hsq : (19730 : ℝ) ^ 2 ≤ w.cutoff ^ 2 := by nlinarith
    nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hA, hB⟩ := cutoff_window w h
  have hc := w.cutoff_pos
  unfold Result
  rw [w.bh_at_cutoff, hbarC]
  constructor
  · rw [lt_div_iff₀ hc]
    norm_num
    nlinarith
  · rw [div_lt_iff₀ hc]
    norm_num
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  obtain ⟨h1, _⟩ := h
  dsimp only [mkWorld, hbarC] at h1
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
  norm_num at h1
