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
/-- ħc in GeV·m, converting GeV^-1 to metres. -/
def hbarc : ℝ := 1973 / 10 ^ 19

/-- Radius (GeV^-1) of one flat extra dimension whose KK tower below the cutoff
has `N` modes: `R Λ = N`. -/
def radiusOne (w : World) : ℝ := (w.numSpecies : ℝ) / w.cutoff

/-- Radius (GeV^-1) of two flat extra dimensions whose KK tower below the cutoff
has `N` modes: `(R Λ)^2 = N`. -/
def radiusTwo (w : World) : ℝ := Real.sqrt (w.numSpecies : ℝ) / w.cutoff

/-- One extra dimension would exceed 1.5e11 m; two would each lie between
0.1 mm and 2 cm. -/
def Result (w : World) : Prop :=
  15 * 10 ^ 10 < radiusOne w * hbarc ∧
  1 / 10 ^ 4 < radiusTwo w * hbarc ∧
  radiusTwo w * hbarc < 2 / 100

-- @@ Proof
lemma key (w : World) :
    w.cutoff * Real.sqrt (w.numSpecies : ℝ) = 122 * 10 ^ 17 := by
  have hN : (0 : ℝ) ≤ (w.numSpecies : ℝ) := Nat.cast_nonneg _
  have hpos : 0 ≤ w.cutoff * Real.sqrt (w.numSpecies : ℝ) :=
    mul_nonneg w.cutoff_pos.le (Real.sqrt_nonneg _)
  have hsq : (w.cutoff * Real.sqrt (w.numSpecies : ℝ)) ^ 2 = (122 * 10 ^ 17) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN, w.species_bound, w.planck_val]
  rw [← Real.sqrt_sq hpos, hsq, Real.sqrt_sq (by norm_num)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨h1, h3⟩ := hw
  have hk := key w
  have hN : (0 : ℝ) ≤ (w.numSpecies : ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hN
  have hc := w.cutoff_pos
  have h2 : Real.sqrt (w.numSpecies : ℝ) / w.cutoff
      = (w.numSpecies : ℝ) / (122 * 10 ^ 17) := by
    rw [div_eq_div_iff hc.ne' (by norm_num)]
    linear_combination (-Real.sqrt (w.numSpecies : ℝ)) * hk + w.cutoff * hs
  have h1' : (w.numSpecies : ℝ) / w.cutoff
      = (w.numSpecies : ℝ) * Real.sqrt (w.numSpecies : ℝ) / (122 * 10 ^ 17) := by
    rw [div_eq_div_iff hc.ne' (by norm_num)]
    linear_combination (-(w.numSpecies : ℝ)) * hk
  have hs3 : (3 : ℝ) * 10 ^ 15 ≤ Real.sqrt (w.numSpecies : ℝ) := by
    have h := Real.sqrt_le_sqrt
      (show ((3 : ℝ) * 10 ^ 15) ^ 2 ≤ (w.numSpecies : ℝ) by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hNs : (10 : ℝ) ^ 31 * (3 * 10 ^ 15)
      ≤ (w.numSpecies : ℝ) * Real.sqrt (w.numSpecies : ℝ) :=
    mul_le_mul h1 hs3 (by norm_num) hN
  refine ⟨?_, ?_, ?_⟩
  · unfold radiusOne hbarc
    rw [h1']
    linarith [hNs]
  · unfold radiusTwo hbarc
    rw [h2]
    linarith
  · unfold radiusTwo hbarc
    rw [h2]
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  have h0 := h.1
  dsimp only [radiusOne, mkWorld, hbarc] at h0
  norm_num [Real.sqrt_one] at h0
