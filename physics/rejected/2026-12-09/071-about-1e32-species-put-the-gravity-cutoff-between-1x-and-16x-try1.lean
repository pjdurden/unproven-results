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
/-- The electroweak scale (Higgs vacuum expectation value), in GeV. -/
def ewScale : ℝ := 246

/-- The black-hole threshold (quantum-gravity cutoff) lies above the electroweak
scale but within a factor of 16 of it. -/
def Result (w : World) : Prop :=
  ewScale < w.bhThreshold ∧ w.bhThreshold < 16 * ewScale

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨h1, h2⟩ := h
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  have hn0 : (0 : ℝ) ≤ (w.numSpecies : ℝ) := Nat.cast_nonneg _
  have hsq1 : (60516 : ℝ) < w.cutoff ^ 2 := by
    by_contra h
    push_neg at h
    have key : w.cutoff ^ 2 * (w.numSpecies : ℝ) ≤ 60516 * 10 ^ 33 := by
      calc w.cutoff ^ 2 * (w.numSpecies : ℝ)
          ≤ 60516 * (w.numSpecies : ℝ) := mul_le_mul_of_nonneg_right h hn0
        _ ≤ 60516 * 10 ^ 33 := by linarith
    rw [hb] at key
    norm_num at key
  have hsq2 : w.cutoff ^ 2 < (15492096 : ℝ) := by
    by_contra h
    push_neg at h
    have key : (15492096 : ℝ) * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) := by
      calc (15492096 : ℝ) * 10 ^ 31
          ≤ 15492096 * (w.numSpecies : ℝ) := by linarith
        _ ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) := mul_le_mul_of_nonneg_right h hn0
    rw [hb] at key
    norm_num at key
  simp only [Result, ewScale, w.bh_at_cutoff]
  constructor
  · nlinarith [hsq1, hc]
  · nlinarith [hsq2, hc]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  obtain ⟨_, h2⟩ := h
  simp only [mkWorld, ewScale, Nat.cast_one, Real.sqrt_one, div_one] at h2
  norm_num at h2
