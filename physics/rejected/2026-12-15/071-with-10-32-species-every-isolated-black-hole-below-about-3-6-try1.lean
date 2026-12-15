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
/-- Hawking temperature of a black hole of mass `m`, in GeV. -/
def hawkingTemp (w : World) (m : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * m)

/-- Horizon area of a Schwarzschild black hole of mass `m`, in GeV^-2. -/
def horizonArea (w : World) (m : ℝ) : ℝ :=
  16 * Real.pi * m ^ 2 / w.planckMass ^ 4

/-- Total black body power radiated into all species, each with two polarizations. -/
def hawkingPower (w : World) (m : ℝ) : ℝ :=
  (w.numSpecies : ℝ) * (Real.pi ^ 2 / 60) * horizonArea w m * hawkingTemp w m ^ 4

/-- A black hole of initial mass `m0` still has positive mass up to time `T`,
while losing mass at the rate given by its Hawking power. -/
def Survives (w : World) (m0 T : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, m 0 = m0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
    0 < m t ∧ HasDerivWithinAt m (-(hawkingPower w (m t))) (Set.Icc (0 : ℝ) T) t

/-- Age of the universe, about 13.8 billion years, in GeV^-1. -/
def cosmicAge : ℝ := 66 * 10 ^ 40

/-- Black holes born at or below 2e48 GeV (about 3.6e24 g) are all gone today,
and those born at or above 1e49 GeV (about 1.8e25 g) are all still present. -/
def Result (w : World) : Prop :=
  (∀ m0 : ℝ, 0 < m0 → m0 ≤ 2 * 10 ^ 48 → ¬ Survives w m0 cosmicAge) ∧
  (∀ m0 : ℝ, 10 ^ 49 ≤ m0 → Survives w m0 cosmicAge)

-- @@ Proof
/-- The constant rate at which the cube of the mass decreases. -/
def lossRate (w : World) : ℝ :=
  (w.numSpecies : ℝ) * w.planckMass ^ 4 / (5120 * Real.pi)

lemma lossRate_nonneg (w : World) : 0 ≤ lossRate w := by
  unfold lossRate
  positivity

lemma power_eq (w : World) {m : ℝ} (hm : 0 < m) :
    3 * m ^ 2 * hawkingPower w m = lossRate w := by
  have hM : w.planckMass ≠ 0 := by
    rw [w.planck_val]
    norm_num
  have hm' : m ≠ 0 := hm.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold hawkingPower horizonArea hawkingTemp lossRate
  field_simp <;> ring

lemma cube_law (w : World) {T : ℝ} (hT : 0 < T) {m : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T,
      0 < m t ∧ HasDerivWithinAt m (-(hawkingPower w (m t))) (Set.Icc (0 : ℝ) T) t) :
    m T ^ 3 + lossRate w * T = m 0 ^ 3 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => m s ^ 3 + lossRate w * s) 0 (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    obtain ⟨hp, hder⟩ := h t ht
    have h1 : HasDerivWithinAt (fun s => m s ^ 3)
        (3 * m t ^ 2 * (-(hawkingPower w (m t)))) (Set.Icc (0 : ℝ) T) t :=
      (hder.pow 3).congr_deriv (by norm_num)
    have h2 : HasDerivWithinAt (fun s => lossRate w * s)
        (lossRate w) (Set.Icc (0 : ℝ) T) t :=
      ((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) T)).const_mul (lossRate w)).congr_deriv
        (mul_one _)
    have hP := power_eq w hp
    exact (h1.add h2).congr_deriv (by linarith)
  have hdiff : DifferentiableOn ℝ (fun s => m s ^ 3 + lossRate w * s)
      (Set.Icc (0 : ℝ) T) := fun t ht => (hd t ht).differentiableWithinAt
  have hzero : ∀ t ∈ Set.Ico (0 : ℝ) T,
      derivWithin (fun s => m s ^ 3 + lossRate w * s) (Set.Icc (0 : ℝ) T) t = 0 :=
    fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc hT t (Set.Ico_subset_Icc_self ht))
  have key : m T ^ 3 + lossRate w * T = m 0 ^ 3 + lossRate w * 0 :=
    constant_of_derivWithin_zero hdiff hzero T ⟨hT.le, le_rfl⟩
  linarith

lemma rpow_aux {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1) = 1 := by
  rw [← Real.rpow_add hu, ← Real.rpow_add hu]
  norm_num

lemma cube_root {x : ℝ} (hx : 0 < x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

lemma root_rate (w : World) {u : ℝ} (hu : 0 < u) :
    -(lossRate w) * (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)
      = -(hawkingPower w (u ^ (1 / 3 : ℝ))) := by
  have hP := power_eq w (Real.rpow_pos_of_pos hu (1 / 3 : ℝ))
  have hA := rpow_aux hu
  have hmain : lossRate w * (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)
      = hawkingPower w (u ^ (1 / 3 : ℝ)) := by
    rw [← hP]
    calc 3 * (u ^ (1 / 3 : ℝ)) ^ 2 * hawkingPower w (u ^ (1 / 3 : ℝ)) * (1 / 3 : ℝ)
          * u ^ ((1 / 3 : ℝ) - 1)
        = hawkingPower w (u ^ (1 / 3 : ℝ))
          * (u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)) := by ring
      _ = hawkingPower w (u ^ (1 / 3 : ℝ)) := by rw [hA, mul_one]
  rw [← hmain]
  ring

lemma survives_iff (w : World) {m0 T : ℝ} (hm : 0 < m0) (hT : 0 < T) :
    Survives w m0 T ↔ lossRate w * T < m0 ^ 3 := by
  constructor
  · rintro ⟨m, h0, h⟩
    have hc := cube_law w hT h
    have hp : 0 < m T ^ 3 := pow_pos (h T ⟨hT.le, le_rfl⟩).1 3
    rw [h0] at hc
    linarith
  · intro hlt
    have hu : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < m0 ^ 3 - lossRate w * t := by
      intro t ht
      have h1 := mul_le_mul_of_nonneg_left ht.2 (lossRate_nonneg w)
      linarith
    refine ⟨fun s => (m0 ^ 3 - lossRate w * s) ^ (1 / 3 : ℝ), ?_, fun t ht =>
      ⟨Real.rpow_pos_of_pos (hu t ht) _, ?_⟩⟩
    · show (m0 ^ 3 - lossRate w * 0) ^ (1 / 3 : ℝ) = m0
      rw [mul_zero, sub_zero]
      exact cube_root hm
    · have hb : HasDerivAt (fun s => m0 ^ 3 - lossRate w * s) (-(lossRate w)) t :=
        (((hasDerivAt_id t).const_mul (lossRate w)).const_sub (m0 ^ 3)).congr_deriv
          (by simp)
      have hr : HasDerivAt (fun s => (m0 ^ 3 - lossRate w * s) ^ (1 / 3 : ℝ))
          (-(lossRate w) * (1 / 3 : ℝ)
            * (m0 ^ 3 - lossRate w * t) ^ ((1 / 3 : ℝ) - 1)) t :=
        hb.rpow_const (Or.inl (hu t ht).ne')
      have h2 := hr.congr_deriv (root_rate w (hu t ht))
      exact h2.hasDerivWithinAt

/-- Fourth power of the Planck mass times the age of the universe. -/
def boost : ℝ := (122 * 10 ^ 17) ^ 4 * (66 * 10 ^ 40)

lemma boost_pos : 0 < boost := by
  unfold boost
  positivity

lemma loss_age (w : World) :
    lossRate w * cosmicAge = (w.numSpecies : ℝ) * boost / (5120 * Real.pi) := by
  unfold lossRate cosmicAge boost
  rw [w.planck_val]
  ring

lemma survives_age_iff (w : World) {m0 : ℝ} (hm : 0 < m0) :
    Survives w m0 cosmicAge ↔
      (w.numSpecies : ℝ) * boost < m0 ^ 3 * (5120 * Real.pi) := by
  have hT : 0 < cosmicAge := by
    unfold cosmicAge
    positivity
  have hc : 0 < 5120 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [survives_iff w hm hT, loss_age, div_lt_iff₀ hc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hlo, hhi⟩ := h
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  constructor
  · intro m0 hm hle
    rw [survives_age_iff w hm, not_lt]
    have h3 : m0 ^ 3 ≤ (2 * 10 ^ 48 : ℝ) ^ 3 := pow_le_pow_left₀ hm.le hle 3
    calc m0 ^ 3 * (5120 * Real.pi)
        ≤ (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * 3.15) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ ≤ (10 : ℝ) ^ 31 * boost := by
          unfold boost
          norm_num
      _ ≤ (w.numSpecies : ℝ) * boost :=
          mul_le_mul_of_nonneg_right hlo boost_pos.le
  · intro m0 hge
    have hm : 0 < m0 := lt_of_lt_of_le (by positivity) hge
    rw [survives_age_iff w hm]
    have h3 : (10 ^ 49 : ℝ) ^ 3 ≤ m0 ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
    calc (w.numSpecies : ℝ) * boost
        ≤ (10 : ℝ) ^ 33 * boost := mul_le_mul_of_nonneg_right hhi boost_pos.le
      _ < (10 ^ 49 : ℝ) ^ 3 * (5120 * 3.14) := by
          unfold boost
          norm_num
      _ ≤ m0 ^ 3 * (5120 * Real.pi) :=
          mul_le_mul h3 (by linarith) (by norm_num) (pow_pos hm 3).le

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 Nat.one_pos, fun h => ?_⟩
  have hm : (0 : ℝ) < 2 * 10 ^ 48 := by positivity
  apply h.1 (2 * 10 ^ 48) hm le_rfl
  rw [survives_age_iff _ hm]
  have hN : ((mkWorld 1 Nat.one_pos).numSpecies : ℝ) = 1 := by
    show ((1 : ℕ) : ℝ) = 1
    exact Nat.cast_one
  rw [hN]
  have hpi1 := Real.pi_gt_d2
  calc (1 : ℝ) * boost
      < (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * 3.14) := by
        unfold boost
        norm_num
    _ ≤ (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Near converse: the fate of these black holes pins down the number of species
to almost exactly the range of the wild claim. -/
theorem almost_reverse : ∀ w : World, Result w →
    (8 * 10 ^ 30 : ℝ) ≤ (w.numSpecies : ℝ) ∧ (w.numSpecies : ℝ) ≤ 12 * 10 ^ 32 := by
  intro w h
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  constructor
  · have hm : (0 : ℝ) < 2 * 10 ^ 48 := by positivity
    have h1 := h.1 (2 * 10 ^ 48) hm le_rfl
    rw [survives_age_iff w hm, not_lt] at h1
    by_contra hc
    have hc' : (w.numSpecies : ℝ) < 8 * 10 ^ 30 := not_le.mp hc
    have h3 : (w.numSpecies : ℝ) * boost < (8 * 10 ^ 30 : ℝ) * boost :=
      mul_lt_mul_of_pos_right hc' boost_pos
    have h4 : (8 * 10 ^ 30 : ℝ) * boost ≤ (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * 3.14) := by
      unfold boost
      norm_num
    have h5 : (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * 3.14)
        ≤ (2 * 10 ^ 48 : ℝ) ^ 3 * (5120 * Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact lt_irrefl _ (h3.trans_le (h4.trans (h5.trans h1)))
  · have hm : (0 : ℝ) < 10 ^ 49 := by positivity
    have h1 := h.2 (10 ^ 49) le_rfl
    rw [survives_age_iff w hm] at h1
    by_contra hc
    have hc' : (12 * 10 ^ 32 : ℝ) < (w.numSpecies : ℝ) := not_le.mp hc
    have h3 : (12 * 10 ^ 32 : ℝ) * boost < (w.numSpecies : ℝ) * boost :=
      mul_lt_mul_of_pos_right hc' boost_pos
    have h4 : (10 ^ 49 : ℝ) ^ 3 * (5120 * 3.15) ≤ (12 * 10 ^ 32 : ℝ) * boost := by
      unfold boost
      norm_num
    have h5 : (10 ^ 49 : ℝ) ^ 3 * (5120 * Real.pi)
        ≤ (10 ^ 49 : ℝ) ^ 3 * (5120 * 3.15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact lt_irrefl _ (h1.trans_le (h5.trans (h4.trans h3.le)))
