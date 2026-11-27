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
/-- Standard four-dimensional Hawking temperature, with the observed Planck mass,
of a black hole whose mass is the formation threshold: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * w.bhThreshold)

/-- The threshold black hole is hotter than `10^13` Planck masses and hotter than
`10^29` times its own mass. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 13 * w.planckMass < hawkingTemp w ∧
    (10 : ℝ) ^ 29 * w.bhThreshold < hawkingTemp w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨hN, _⟩ := hH
  have hL : 0 < w.cutoff := w.cutoff_pos
  have hMpos : 0 < w.planckMass := by rw [w.planck_val]; norm_num
  have hsb : w.cutoff ^ 2 * (w.numSpecies : ℝ) = w.planckMass ^ 2 := w.species_bound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hL2 : 0 < w.cutoff ^ 2 := by positivity
  have hden : 0 < 8 * Real.pi * w.cutoff := by positivity
  unfold Result hawkingTemp
  rw [w.bh_at_cutoff]
  have hpisq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hN1 : 64 * Real.pi ^ 2 * (10 : ℝ) ^ 26 < (w.numSpecies : ℝ) := by nlinarith
  have k1 : (8 * Real.pi * (10 : ℝ) ^ 13 * w.cutoff) ^ 2 < w.planckMass ^ 2 := by
    rw [← hsb]
    nlinarith [mul_lt_mul_of_pos_left hN1 hL2]
  have ha : 0 < 8 * Real.pi * (10 : ℝ) ^ 13 * w.cutoff := by positivity
  have k2 : 8 * Real.pi * (10 : ℝ) ^ 13 * w.cutoff < w.planckMass := by
    by_contra hh
    push_neg at hh
    have := mul_le_mul hh hh hMpos.le ha.le
    nlinarith
  have hN2 : 8 * Real.pi * (10 : ℝ) ^ 29 < (w.numSpecies : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_lt_mul_of_pos_left k2 hMpos]
  · rw [lt_div_iff₀ hden, ← hsb]
    nlinarith [mul_lt_mul_of_pos_left hN2 hL2]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  unfold Result at h
  obtain ⟨h1, _⟩ := h
  dsimp only [hawkingTemp, mkWorld] at h1
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
  have hpi := Real.pi_gt_three
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith
