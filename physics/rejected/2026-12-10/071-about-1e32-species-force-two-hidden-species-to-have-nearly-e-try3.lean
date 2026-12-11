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
/-- Mass resolution in GeV: 1e-27 GeV = 1e-18 eV. -/
def massSplit : ℝ := 1 / 10 ^ 27

/-- Any assignment of masses in `[0, cutoff]` to the gravitationally coupled
species has two distinct species whose masses differ by less than `massSplit`. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massSplit

-- @@ Proof
theorem cutoff_lt (w : World) (h : Hypothesis w) : w.cutoff < 4000 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hN := h.1
  have hc := w.cutoff_pos
  by_contra hcon
  push_neg at hcon
  have h1 : (4000:ℝ) ^ 2 ≤ w.cutoff ^ 2 := by nlinarith
  have h2 : (4000:ℝ) ^ 2 * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul h1 hN (by positivity) (by positivity)
  rw [hb] at h2
  norm_num at h2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h m hm
  have hδ : (0:ℝ) < massSplit := by unfold massSplit; norm_num
  have hcut := cutoff_lt w h
  have hNnat : (10 ^ 31 : ℕ) ≤ w.numSpecies := by exact_mod_cast h.1
  have hcard : 4 * 10 ^ 30 < w.numSpecies := lt_of_lt_of_le (by norm_num) hNnat
  have hbox : ∀ i, ⌊m i / massSplit⌋₊ < 4 * 10 ^ 30 := by
    intro i
    have hlt : m i < 4000 := lt_of_le_of_lt (hm i).2 hcut
    have hnn : 0 ≤ m i / massSplit := div_nonneg (hm i).1 hδ.le
    rw [Nat.floor_lt hnn]
    have e : m i / massSplit = m i * 10 ^ 27 := by
      unfold massSplit
      rw [div_div_eq_mul_div, div_one]
    rw [e]
    calc m i * 10 ^ 27 < 4000 * 10 ^ 27 := mul_lt_mul_of_pos_right hlt (by norm_num)
      _ = ((4 * 10 ^ 30 : ℕ) : ℝ) := by norm_num
  let f : Fin w.numSpecies → Fin (4 * 10 ^ 30) := fun i => ⟨⌊m i / massSplit⌋₊, hbox i⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hcard)
  have hk : ⌊m i / massSplit⌋₊ = ⌊m j / massSplit⌋₊ := congrArg Fin.val hf
  refine ⟨i, j, hij, ?_⟩
  have hi1 := Nat.floor_le (div_nonneg (hm i).1 hδ.le)
  have hi2 := Nat.lt_floor_add_one (m i / massSplit)
  have hj1 := Nat.floor_le (div_nonneg (hm j).1 hδ.le)
  have hj2 := Nat.lt_floor_add_one (m j / massSplit)
  rw [hk] at hi1 hi2
  rw [abs_sub_lt_iff]
  constructor
  · have : (m i - m j) / massSplit < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this
  · have : (m j - m i) / massSplit < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro hR
  obtain ⟨i, j, hij, -⟩ :=
    hR (fun _ => 0) (fun _ => ⟨le_refl _, (World.cutoff_pos _).le⟩)
  have hi := i.isLt
  have hj := j.isLt
  simp only [mkWorld] at hi hj
  exact hij (Fin.ext (by omega))
