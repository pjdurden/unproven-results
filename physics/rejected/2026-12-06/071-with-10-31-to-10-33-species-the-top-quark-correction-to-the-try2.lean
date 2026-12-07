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

/-- Top-quark Yukawa coupling, rounded up to 1. -/
def topYukawa : ℝ := 1

/-- One-loop top-quark correction to the Higgs mass squared, cut off at the
quantum-gravity scale: `3 y_t^2 Λ^2 / (8 π^2)`, in GeV². -/
def topLoopShift (w : World) : ℝ :=
  3 * topYukawa ^ 2 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- The top-loop correction to the Higgs mass squared is less than 40 times
the Higgs mass squared (fine-tuning no worse than about 1 in 40). -/
def Result (w : World) : Prop :=
  topLoopShift w < 40 * higgsMass ^ 2

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨hlo, -⟩ := hH
  have h1 := w.species_bound
  rw [w.planck_val] at h1
  have hc2 : w.cutoff ^ 2 * (10 : ℝ) ^ 31 ≤ (122 * 10 ^ 17 : ℝ) ^ 2 := by
    calc w.cutoff ^ 2 * (10 : ℝ) ^ 31
        ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
      _ = (122 * 10 ^ 17 : ℝ) ^ 2 := h1
  have hc : w.cutoff ^ 2 ≤ 14884000 := by
    have h : w.cutoff ^ 2 ≤ (122 * 10 ^ 17 : ℝ) ^ 2 / (10 : ℝ) ^ 31 := by
      rw [le_div_iff₀ (by positivity)]
      exact hc2
    norm_num at h ⊢
    linarith
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  unfold Result topLoopShift topYukawa higgsMass
  rw [div_lt_iff₀ hpos]
  nlinarith [hc, hpi2]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  show ¬ (3 * (1 : ℝ) ^ 2 * ((122 * 10 ^ 17 : ℝ) / Real.sqrt ((1 : ℕ) : ℝ)) ^ 2
      / (8 * Real.pi ^ 2) < 40 * (125 : ℝ) ^ 2)
  simp only [Nat.cast_one, Real.sqrt_one, div_one]
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hpos : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  rw [not_lt, le_div_iff₀ hpos]
  nlinarith [hpi]
