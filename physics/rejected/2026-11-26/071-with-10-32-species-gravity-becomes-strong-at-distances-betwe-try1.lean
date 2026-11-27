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
/-- ħ c in GeV · metre (1.973e-16). -/
def hbarC : ℝ := 1973 / 10 ^ 19

/-- The length scale, in metres, at which gravity becomes strong. -/
def gravityLength (w : World) : ℝ := hbarC / w.cutoff

def Result (w : World) : Prop :=
  1 / (10 : ℝ) ^ 20 < gravityLength w ∧ gravityLength w < 1 / (10 : ℝ) ^ 18

-- @@ Proof
theorem cutoff_lt (w : World) (h1 : (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ)) :
    w.cutoff < 19730 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  by_contra h
  push_neg at h
  have hsq : (19730 : ℝ) ^ 2 ≤ w.cutoff ^ 2 := by nlinarith
  have hm : (19730 : ℝ) ^ 2 * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul hsq h1 (by positivity) (by positivity)
  rw [hb] at hm
  norm_num at hm

theorem cutoff_gt (w : World) (h2 : (w.numSpecies : ℝ) ≤ (10 : ℝ) ^ 33) :
    1973 / 10 < w.cutoff := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  by_contra h
  push_neg at h
  have hsq : w.cutoff ^ 2 ≤ ((1973 : ℝ) / 10) ^ 2 := by nlinarith
  have hm : w.cutoff ^ 2 * (w.numSpecies : ℝ) ≤ ((1973 : ℝ) / 10) ^ 2 * 10 ^ 33 :=
    mul_le_mul hsq h2 (by positivity) (by positivity)
  rw [hb] at hm
  norm_num at hm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  have hc := w.cutoff_pos
  have hup := cutoff_lt w h1
  have hlow := cutoff_gt w h2
  unfold Result gravityLength hbarC
  constructor
  · rw [lt_div_iff₀ hc]
    norm_num
    linarith
  · rw [div_lt_iff₀ hc]
    norm_num
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  unfold Result at h
  obtain ⟨h1, -⟩ := h
  simp only [gravityLength, hbarC, mkWorld] at h1
  norm_num at h1
