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
/-- Hawking temperature (GeV) of a 4D Schwarzschild black hole of mass `M` (GeV),
computed with the observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A threshold-mass black hole, treated as an ordinary Schwarzschild black hole,
would have Hawking temperature between 1e29 and 1e32 times its own mass. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 29 * w.bhThreshold < hawkingTemp w w.bhThreshold ∧
    hawkingTemp w w.bhThreshold < (10 : ℝ) ^ 32 * w.bhThreshold

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨hlo, hhi⟩ := hH
  have hΛ := w.cutoff_pos
  have hΛ2 : 0 < w.cutoff ^ 2 := by positivity
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpos : 0 < 8 * Real.pi * w.cutoff := by positivity
  have hA : (10 : ℝ) ^ 29 * (8 * Real.pi) < (w.numSpecies : ℝ) := by
    have h1 : (10 : ℝ) ^ 29 * (8 * Real.pi) ≤ (10 : ℝ) ^ 29 * 32 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (10 : ℝ) ^ 29 * 32 < (10 : ℝ) ^ 31 := by norm_num
    linarith
  have hB : (w.numSpecies : ℝ) < (10 : ℝ) ^ 32 * (8 * Real.pi) := by
    have h1 : (10 : ℝ) ^ 32 * 24 ≤ (10 : ℝ) ^ 32 * (8 * Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (10 : ℝ) ^ 33 < (10 : ℝ) ^ 32 * 24 := by norm_num
    linarith
  unfold Result hawkingTemp
  rw [w.bh_at_cutoff, ← w.species_bound]
  constructor
  · rw [lt_div_iff₀ hpos]
    have h := mul_lt_mul_of_pos_right hA hΛ2
    nlinarith
  · rw [div_lt_iff₀ hpos]
    have h := mul_lt_mul_of_pos_right hB hΛ2
    nlinarith

lemma not_result_of_one (w : World) (h1 : w.numSpecies = 1) : ¬ Result w := by
  intro hR
  obtain ⟨hlo, -⟩ := hR
  unfold hawkingTemp at hlo
  rw [w.bh_at_cutoff, ← w.species_bound, h1] at hlo
  have hΛ := w.cutoff_pos
  have hΛ2 : 0 < w.cutoff ^ 2 := by positivity
  have hpos : 0 < 8 * Real.pi * w.cutoff := by positivity
  rw [lt_div_iff₀ hpos] at hlo
  push_cast at hlo
  have hpi := Real.pi_gt_three
  have hc : (1 : ℝ) < (10 : ℝ) ^ 29 * (8 * Real.pi) := by
    have h1 : (10 : ℝ) ^ 29 * 24 ≤ (10 : ℝ) ^ 29 * (8 * Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 : ℝ) < (10 : ℝ) ^ 29 * 24 := by norm_num
    linarith
  have h := mul_lt_mul_of_pos_right hc hΛ2
  nlinarith

theorem needs : ∃ w, ¬ Result w :=
  ⟨mkWorld 1 (by norm_num), not_result_of_one _ rfl⟩
