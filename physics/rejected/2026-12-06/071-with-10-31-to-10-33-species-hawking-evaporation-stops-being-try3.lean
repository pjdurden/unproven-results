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
/-- One gram expressed in GeV (1 g is about 5.61e23 GeV). -/
def gram : ℝ := 561 * 10 ^ 21

/-- Hawking temperature of a black hole of mass `M` (GeV), in GeV:
`T = M_P^2 / (8 π M)` in natural units. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A 10^9 gram black hole radiates above the microscopic black hole threshold,
while a 10^11 gram black hole radiates below it. -/
def Result (w : World) : Prop :=
  w.bhThreshold < hawkingTemp w (10 ^ 9 * gram) ∧
    hawkingTemp w (10 ^ 11 * gram) < w.bhThreshold

-- @@ Proof
lemma cutoff_lt (w : World) (h : Hypothesis w) : w.cutoff < 3900 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  have h2 : w.cutoff ^ 2 * (10 : ℝ) ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hsq : w.cutoff ^ 2 < 3900 ^ 2 := by nlinarith
  nlinarith

lemma cutoff_gt (w : World) (h : Hypothesis w) : 380 < w.cutoff := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  have h2 : w.cutoff ^ 2 * (w.numSpecies : ℝ) ≤ w.cutoff ^ 2 * (10 : ℝ) ^ 33 :=
    mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hsq : 380 ^ 2 < w.cutoff ^ 2 := by nlinarith
  nlinarith

lemma temp9 (w : World) : 4000 < hawkingTemp w (10 ^ 9 * gram) := by
  unfold hawkingTemp gram
  rw [w.planck_val, lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_le_four, Real.pi_pos]

lemma temp11 (w : World) : hawkingTemp w (10 ^ 11 * gram) < 380 := by
  unfold hawkingTemp gram
  rw [w.planck_val, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, Real.pi_pos]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  rw [w.bh_at_cutoff]
  have a := cutoff_lt w h
  have b := cutoff_gt w h
  have c := temp9 w
  have d := temp11 w
  constructor
  · linarith
  · linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  rintro ⟨h1, -⟩
  have hT : hawkingTemp (mkWorld 1 (by norm_num)) (10 ^ 9 * gram) < 20000 := by
    unfold hawkingTemp gram
    rw [div_lt_iff₀ (by positivity)]
    show (122 * 10 ^ 17 : ℝ) ^ 2 < 20000 * (8 * Real.pi * (10 ^ 9 * (561 * 10 ^ 21)))
    nlinarith [Real.pi_gt_three, Real.pi_pos]
  have hc : (mkWorld 1 (by norm_num)).bhThreshold = 122 * 10 ^ 17 := by
    show (122 * 10 ^ 17 : ℝ) / Real.sqrt ((1 : ℕ) : ℝ) = 122 * 10 ^ 17
    simp
  rw [hc] at h1
  linarith
