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
/-- top Yukawa coupling (taken as 1) -/
def topYukawa : ℝ := 1

/-- observed Higgs mass, GeV -/
def higgsMass : ℝ := 125

/-- top quark mass, GeV -/
def topMass : ℝ := 173

/-- one-loop top-quark correction to the Higgs mass squared with cutoff `Λ` -/
def topLoopShift (Λ : ℝ) : ℝ := 3 * topYukawa ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2)

/-- The gravity cutoff lies above the top-pair threshold, and the top-loop
correction to the Higgs mass squared is at most 40 times its observed value. -/
def Result (w : World) : Prop :=
  2 * topMass < w.cutoff ∧ topLoopShift w.cutoff ≤ 40 * higgsMass ^ 2

-- @@ Proof
lemma cutoff_sq_bounds (w : World) (h : Hypothesis w) :
    148840 ≤ w.cutoff ^ 2 ∧ w.cutoff ^ 2 ≤ 14884000 := by
  unfold Hypothesis at h
  obtain ⟨h1, h2⟩ := h
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc : 0 ≤ w.cutoff ^ 2 := sq_nonneg _
  have p2 := mul_le_mul_of_nonneg_left h2 hc
  have p1 := mul_le_mul_of_nonneg_left h1 hc
  constructor
  · nlinarith
  · nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hlo, hhi⟩ := cutoff_sq_bounds w h
  have hpos := w.cutoff_pos
  unfold Result
  refine ⟨?_, ?_⟩
  · unfold topMass
    by_contra hcon
    push_neg at hcon
    nlinarith
  · unfold topLoopShift topYukawa higgsMass
    have hpi := Real.pi_gt_three
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    have hden : 0 < 8 * Real.pi ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨_, h⟩ := hR
  dsimp only [mkWorld] at h
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h
  unfold topLoopShift topYukawa higgsMass at h
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hden : 0 < 8 * Real.pi ^ 2 := by positivity
  rw [div_le_iff₀ hden] at h
  nlinarith
