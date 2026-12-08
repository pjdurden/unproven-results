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
/-- Reduced Planck constant in GeV·s. -/
def hbarGeVs : ℝ := 6582 / 10 ^ 28

/-- Proton mass in GeV. -/
def protonMass : ℝ := 938 / 1000

/-- Lifetime estimate (seconds) for proton decay induced by baryon-violating
dimension-6 operators suppressed by the gravitational cutoff: ħ Λ^4 / m_p^5. -/
def gravProtonLifetime (w : World) : ℝ :=
  hbarGeVs * w.cutoff ^ 4 / protonMass ^ 5

/-- Gravity-induced proton decay would happen in under one nanosecond. -/
def Result (w : World) : Prop :=
  gravProtonLifetime w < 1 / 10 ^ 9

-- @@ Proof
lemma cutoff_sq_le (w : World) (h : Hypothesis w) :
    w.cutoff ^ 2 ≤ 14884 * 10 ^ 3 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc : 0 ≤ w.cutoff ^ 2 := sq_nonneg _
  have h1 : (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ) := h.1
  have hm := mul_le_mul_of_nonneg_left h1 hc
  nlinarith [hm, hb]

lemma cutoff_four_le (w : World) (h : Hypothesis w) :
    w.cutoff ^ 4 ≤ (14884 * 10 ^ 3) * (14884 * 10 ^ 3) := by
  have h2 := cutoff_sq_le w h
  have hm := mul_le_mul h2 h2 (sq_nonneg _) (by norm_num)
  calc w.cutoff ^ 4 = w.cutoff ^ 2 * w.cutoff ^ 2 := by ring
    _ ≤ (14884 * 10 ^ 3) * (14884 * 10 ^ 3) := hm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h4 := cutoff_four_le w h
  unfold Result gravProtonLifetime hbarGeVs protonMass
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith [h4]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  unfold Result gravProtonLifetime hbarGeVs protonMass
  simp only [mkWorld, Nat.cast_one, Real.sqrt_one, div_one]
  norm_num
