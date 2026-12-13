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
/-- Summed zero-point vacuum energy of all species, each cut off at `Λ`, in GeV^4. -/
def vacEnergy (w : World) : ℝ :=
  (w.numSpecies : ℝ) * w.cutoff ^ 4 / (16 * Real.pi ^ 2)

/-- Naive single-species vacuum energy cut off at the Planck mass, in GeV^4. -/
def planckVacEnergy (w : World) : ℝ :=
  w.planckMass ^ 4 / (16 * Real.pi ^ 2)

/-- Observed dark energy density, about 3e-47 GeV^4. -/
def darkEnergy : ℝ := 3 / 10 ^ 47

/-- Species suppress the vacuum energy by at least 31 orders of magnitude,
yet it still exceeds the observed dark energy by more than 87 orders. -/
def Result (w : World) : Prop :=
  vacEnergy w ≤ planckVacEnergy w / 10 ^ 31 ∧ 10 ^ 87 * darkEnergy < vacEnergy w

-- @@ Proof
lemma key (w : World) :
    (w.numSpecies : ℝ) * w.cutoff ^ 4 * (w.numSpecies : ℝ) = w.planckMass ^ 4 := by
  have h := w.species_bound
  calc (w.numSpecies : ℝ) * w.cutoff ^ 4 * (w.numSpecies : ℝ)
      = (w.cutoff ^ 2 * (w.numSpecies : ℝ)) ^ 2 := by ring
    _ = (w.planckMass ^ 2) ^ 2 := by rw [h]
    _ = w.planckMass ^ 4 := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  have hk := key w
  have hV0 : 0 ≤ (w.numSpecies : ℝ) * w.cutoff ^ 4 := by positivity
  have hc : 0 < 16 * Real.pi ^ 2 := by positivity
  unfold Result vacEnergy planckVacEnergy darkEnergy
  constructor
  · have hA := mul_le_mul_of_nonneg_left h1 hV0
    rw [hk] at hA
    have hB : (w.numSpecies : ℝ) * w.cutoff ^ 4 ≤ w.planckMass ^ 4 / 10 ^ 31 := by
      rw [le_div_iff₀ (by positivity)]
      exact hA
    calc (w.numSpecies : ℝ) * w.cutoff ^ 4 / (16 * Real.pi ^ 2)
        ≤ w.planckMass ^ 4 / 10 ^ 31 / (16 * Real.pi ^ 2) := by gcongr
      _ = w.planckMass ^ 4 / (16 * Real.pi ^ 2) / 10 ^ 31 := by ring
  · have hA := mul_le_mul_of_nonneg_left h2 hV0
    rw [hk, w.planck_val] at hA
    have hc4 : 16 * Real.pi ^ 2 ≤ 256 := by
      nlinarith [Real.pi_pos, Real.pi_le_four]
    have hP : (2:ℝ) * 10 ^ 76 ≤ (122 * 10 ^ 17) ^ 4 := by norm_num
    have hV : (2:ℝ) * 10 ^ 43 ≤ (w.numSpecies : ℝ) * w.cutoff ^ 4 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_right hcon (by positivity : (0:ℝ) < 10 ^ 33)
      have e : (2:ℝ) * 10 ^ 43 * 10 ^ 33 = 2 * 10 ^ 76 := by norm_num
      linarith
    have e2 : (10:ℝ) ^ 87 * (3 / 10 ^ 47) = 3 * 10 ^ 40 := by norm_num
    rw [lt_div_iff₀ hc, e2]
    have e3 : (3:ℝ) * 10 ^ 40 * 256 < 2 * 10 ^ 43 := by norm_num
    have h4 : (3:ℝ) * 10 ^ 40 * (16 * Real.pi ^ 2) ≤ 3 * 10 ^ 40 * 256 :=
      mul_le_mul_of_nonneg_left hc4 (by positivity)
    linarith

lemma fails_of_one (w : World) (h1 : w.numSpecies = 1) : ¬ Result w := by
  rintro ⟨h, -⟩
  have hN : (w.numSpecies : ℝ) = 1 := by rw [h1]; norm_num
  have hk := key w
  rw [hN, w.planck_val] at hk
  have h' : w.cutoff ^ 4 = (122 * 10 ^ 17 : ℝ) ^ 4 := by linarith
  unfold vacEnergy planckVacEnergy at h
  rw [hN, h', w.planck_val] at h
  have h3 : (122 * 10 ^ 17 : ℝ) ^ 4 / (16 * Real.pi ^ 2) / 10 ^ 31
      < (122 * 10 ^ 17 : ℝ) ^ 4 / (16 * Real.pi ^ 2) :=
    div_lt_self (by positivity) (by norm_num)
  have h4 : 1 * (122 * 10 ^ 17 : ℝ) ^ 4 / (16 * Real.pi ^ 2)
      = (122 * 10 ^ 17 : ℝ) ^ 4 / (16 * Real.pi ^ 2) := by ring
  linarith

theorem needs : ∃ w, ¬ Result w :=
  ⟨mkWorld 1 (by norm_num), fails_of_one _ rfl⟩
