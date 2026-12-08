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
/-- Higgs boson mass in GeV. -/
def higgsMass : ℝ := 125

/-- One-loop top-quark shift of the Higgs mass squared (top Yukawa set to 1),
cut off at the quantum-gravity scale, in GeV^2. -/
def topLoopShift (w : World) : ℝ := 3 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- One-loop vacuum-energy shift cut off at the quantum-gravity scale, in GeV^4. -/
def vacuumShift (w : World) : ℝ := w.cutoff ^ 4 / (16 * Real.pi ^ 2)

/-- Observed dark-energy density, in GeV^4. -/
def observedVacuumEnergy : ℝ := 26 / 10 ^ 48

/-- The Higgs mass needs tuning no worse than 1 part in 100, while the
cosmological constant still needs tuning of at least 1 part in 10^54. -/
def Result (w : World) : Prop :=
  topLoopShift w ≤ 100 * higgsMass ^ 2 ∧
  10 ^ 54 * observedVacuumEnergy ≤ vacuumShift w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨h1, h2⟩ := hH
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc2 : (0 : ℝ) ≤ w.cutoff ^ 2 := sq_nonneg _
  have m1 := mul_le_mul_of_nonneg_left h1 hc2
  have m2 := mul_le_mul_of_nonneg_left h2 hc2
  have up : w.cutoff ^ 2 ≤ 14884 * 10 ^ 3 := by nlinarith
  have low : (148840 : ℝ) ≤ w.cutoff ^ 2 := by nlinarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpos := Real.pi_pos
  have hp9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp16 : Real.pi ^ 2 ≤ 16 := by nlinarith
  constructor
  · unfold topLoopShift higgsMass
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · unfold vacuumShift observedVacuumEnergy
    rw [le_div_iff₀ (by positivity)]
    have h4 : w.cutoff ^ 4 = (w.cutoff ^ 2) ^ 2 := by ring
    have hc4 : (148840 : ℝ) ^ 2 ≤ (w.cutoff ^ 2) ^ 2 := by nlinarith
    rw [h4]
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  rintro ⟨h, -⟩
  have hc : (mkWorld 1 (by norm_num)).cutoff = 122 * 10 ^ 17 := by
    simp [mkWorld]
  unfold topLoopShift higgsMass at h
  rw [hc, div_le_iff₀ (by positivity)] at h
  have hpi4 := Real.pi_le_four
  have hpos := Real.pi_pos
  have hp16 : Real.pi ^ 2 ≤ 16 := by nlinarith
  nlinarith
