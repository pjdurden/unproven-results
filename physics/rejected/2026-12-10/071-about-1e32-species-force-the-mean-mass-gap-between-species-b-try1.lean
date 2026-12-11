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
/-- Mean mass spacing of the `N` species when they fill the range up to the
cutoff is at most `10^-27` GeV. -/
def Result (w : World) : Prop :=
  w.cutoff / (w.numSpecies : ℝ) ≤ 1 / 10 ^ 27

-- @@ Proof
lemma spacing_key (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (h1 : (10 : ℝ) ^ 31 ≤ x)
    (hb : c ^ 2 * x = (122 * 10 ^ 17 : ℝ) ^ 2) : c ≤ 1 / 10 ^ 27 * x := by
  have t0 : (0 : ℝ) ≤ 10 ^ 31 := by positivity
  have h2 : (10 : ℝ) ^ 31 * 10 ^ 31 ≤ x * x := mul_le_mul h1 h1 t0 hx.le
  have h3 : (10 : ℝ) ^ 31 * 10 ^ 31 * 10 ^ 31 ≤ x * x * x :=
    mul_le_mul h2 h1 t0 (by positivity)
  by_contra hlt
  push_neg at hlt
  have ha0 : (0 : ℝ) ≤ 1 / 10 ^ 27 * x := by positivity
  have hpos : 0 < (c - 1 / 10 ^ 27 * x) * (c + 1 / 10 ^ 27 * x) :=
    mul_pos (by linarith) (by linarith)
  have hsq : (1 / 10 ^ 27 * x) ^ 2 < c ^ 2 := by nlinarith [hpos]
  have hm : (1 / 10 ^ 27 * x) ^ 2 * x < c ^ 2 * x := mul_lt_mul_of_pos_right hsq hx
  rw [hb] at hm
  have he : (1 / 10 ^ 27 * x) ^ 2 * x = x * x * x / 10 ^ 54 := by ring
  rw [he, div_lt_iff₀ (by positivity)] at hm
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨h1, _⟩ := hw
  have hc : 0 < w.cutoff := w.cutoff_pos
  have hb : w.cutoff ^ 2 * (w.numSpecies : ℝ) = (122 * 10 ^ 17 : ℝ) ^ 2 := by
    rw [w.species_bound, w.planck_val]
  have hN : (0 : ℝ) < (w.numSpecies : ℝ) := by exact_mod_cast w.species_pos
  unfold Result
  rw [div_le_iff₀ hN]
  exact spacing_key _ _ hN hc h1 hb

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  simp only [Result, mkWorld, Nat.cast_one, Real.sqrt_one, div_one]
  norm_num
