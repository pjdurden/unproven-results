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
/-- Smallest semiclassical black hole: its Schwarzschild radius `2 M / M_P^2`
equals the cutoff length `1 / Λ`, so `M = M_P^2 / (2 Λ)` (GeV). -/
def minBHMass (w : World) : ℝ :=
  w.planckMass ^ 2 / (2 * w.cutoff)

/-- Hawking temperature (GeV) of a black hole of mass `M` (GeV), using the
observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- Kilograms per GeV of mass-energy. -/
def kgPerGeV : ℝ := 178266 / 10 ^ 32

/-- The smallest semiclassical black hole weighs more than 3e7 kg and its
Hawking temperature lies between 20 GeV and 330 GeV. -/
def Result (w : World) : Prop :=
  3 * 10 ^ 7 < minBHMass w * kgPerGeV ∧
  20 < hawkingTemp w (minBHMass w) ∧
  hawkingTemp w (minBHMass w) < 330

-- @@ Proof
lemma temp_eq (w : World) :
    hawkingTemp w (minBHMass w) = w.cutoff / (4 * Real.pi) := by
  unfold hawkingTemp minBHMass
  have hP : w.planckMass ≠ 0 := by rw [w.planck_val]; norm_num
  have hL : w.cutoff ≠ 0 := w.cutoff_pos.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  try ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨h1, h2⟩ := hH
  have hL0 := w.cutoff_pos
  have hb : w.cutoff ^ 2 * (w.numSpecies : ℝ) = (122 * 10 ^ 17) ^ 2 := by
    rw [w.species_bound, w.planck_val]
  have hup : w.cutoff ^ 2 ≤ 14884000 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg w.cutoff)]
  have hlo : 148840 ≤ w.cutoff ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg w.cutoff)]
  have hLu : w.cutoff < 3860 := by nlinarith
  have hLl : 385 < w.cutoff := by nlinarith
  unfold Result
  refine ⟨?_, ?_, ?_⟩
  · unfold minBHMass kgPerGeV
    rw [w.planck_val]
    have hm : (19 : ℝ) * 10 ^ 33 < (122 * 10 ^ 17) ^ 2 / (2 * w.cutoff) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith [hm]
  · rw [temp_eq, lt_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  · rw [temp_eq, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨_, _, h⟩ := hR
  rw [temp_eq] at h
  have hc : (mkWorld 1 (by norm_num)).cutoff = 122 * 10 ^ 17 := by
    show (122 * 10 ^ 17 : ℝ) / Real.sqrt ((1 : ℕ) : ℝ) = 122 * 10 ^ 17
    rw [Nat.cast_one, Real.sqrt_one, div_one]
  rw [hc, div_lt_iff₀ (by positivity)] at h
  nlinarith [Real.pi_le_four]
