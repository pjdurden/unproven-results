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
/-- Higgs boson mass, in GeV. -/
def higgsMass : ℝ := 125

/-- One-loop top-quark correction to the Higgs mass squared, with top Yukawa
coupling 1, cut off at the quantum-gravity scale: `3 Λ^2 / (8 π^2)`, in GeV^2. -/
def topLoop (w : World) : ℝ := 3 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- The top-loop correction to the Higgs mass squared is comparable to `m_h^2`:
more than a fifth of it and less than forty times it. -/
def Result (w : World) : Prop :=
  higgsMass ^ 2 / 5 < topLoop w ∧ topLoop w < 40 * higgsMass ^ 2

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc : 0 ≤ w.cutoff ^ 2 := sq_nonneg _
  have e1 := mul_le_mul_of_nonneg_left h2 hc
  have e2 := mul_le_mul_of_nonneg_left h1 hc
  have hlo : (148840 : ℝ) ≤ w.cutoff ^ 2 := by nlinarith
  have hhi : w.cutoff ^ 2 ≤ 14884000 := by nlinarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpp := Real.pi_pos
  have hsq1 : 9 < Real.pi ^ 2 := by nlinarith
  have hsq2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hden : 0 < 8 * Real.pi ^ 2 := by positivity
  unfold Result topLoop higgsMass
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  unfold Result at h
  obtain ⟨_, h2⟩ := h
  simp only [topLoop, higgsMass, mkWorld, Nat.cast_one, Real.sqrt_one, div_one] at h2
  have hpp := Real.pi_pos
  have h4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four]
  have hden : 0 < 8 * Real.pi ^ 2 := by positivity
  rw [div_lt_iff₀ hden] at h2
  nlinarith
