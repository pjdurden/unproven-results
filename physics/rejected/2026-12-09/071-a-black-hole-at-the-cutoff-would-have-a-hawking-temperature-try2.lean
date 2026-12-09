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
/-- Semiclassical Hawking temperature (GeV) of a black hole of mass `M` (GeV),
computed with the observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A black hole at the formation threshold would be trans-Planckian hot:
its naive Hawking temperature exceeds 10^14 Planck masses. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 14 * w.planckMass < hawkingTemp w w.bhThreshold

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hlo, _⟩ := hw
  unfold Result hawkingTemp
  rw [w.bh_at_cutoff]
  have hΛ : 0 < w.cutoff := w.cutoff_pos
  have hsb : w.cutoff ^ 2 * (w.numSpecies : ℝ) = w.planckMass ^ 2 := w.species_bound
  have hMpos : 0 < w.planckMass := by rw [w.planck_val]; norm_num
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 < 8 * Real.pi * 10 ^ 14 * w.cutoff :=
    mul_pos (mul_pos (mul_pos (by norm_num) hpi0) (by norm_num)) hΛ
  have hΛ2 : 0 < w.cutoff ^ 2 := pow_pos hΛ 2
  have hsq : (8 * Real.pi * 10 ^ 14 * w.cutoff) ^ 2 < w.planckMass ^ 2 := by
    have h1 : (8 * Real.pi * 10 ^ 14 * w.cutoff) ^ 2
        = (64 * 10 ^ 28) * Real.pi ^ 2 * w.cutoff ^ 2 := by ring
    have h2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hpi) (by linarith : (0:ℝ) < Real.pi + 3.15)]
    have h3 : (64 * 10 ^ 28) * Real.pi ^ 2 * w.cutoff ^ 2
        < (64 * 10 ^ 28) * (3.15 : ℝ) ^ 2 * w.cutoff ^ 2 := by
      have := mul_lt_mul_of_pos_left h2 (by norm_num : (0:ℝ) < 64 * 10 ^ 28)
      exact mul_lt_mul_of_pos_right this hΛ2
    have h4 : (64 * 10 ^ 28 : ℝ) * (3.15 : ℝ) ^ 2 * w.cutoff ^ 2
        < (10 : ℝ) ^ 31 * w.cutoff ^ 2 := by
      apply mul_lt_mul_of_pos_right _ hΛ2
      norm_num
    have h5 : (10 : ℝ) ^ 31 * w.cutoff ^ 2 ≤ (w.numSpecies : ℝ) * w.cutoff ^ 2 :=
      mul_le_mul_of_nonneg_right hlo hΛ2.le
    rw [h1]
    nlinarith [h3, h4, h5, hsb]
  have hx : 8 * Real.pi * 10 ^ 14 * w.cutoff < w.planckMass := by
    by_contra h
    push_neg at h
    have := mul_le_mul h h hMpos.le hx0.le
    nlinarith [hsq, this]
  have hden : 0 < 8 * Real.pi * w.cutoff :=
    mul_pos (mul_pos (by norm_num) hpi0) hΛ
  rw [lt_div_iff₀ hden]
  have := mul_lt_mul_of_pos_left hx hMpos
  nlinarith [this]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  dsimp only [Result, hawkingTemp, mkWorld]
  simp only [Nat.cast_one, Real.sqrt_one, div_one]
  rw [not_lt, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]
