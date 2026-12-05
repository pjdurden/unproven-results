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
/-- A mass splitting of 1e-27 GeV, that is 1e-18 eV. -/
def massGap : ℝ := 1 / 10 ^ 27

/-- However the `N` species are given masses in `[0, Λ]`, two distinct species
have masses closer than 1e-18 eV. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massGap

-- @@ Proof
theorem cutoff_le_3900 (w : World) (h : Hypothesis w) : w.cutoff ≤ 3900 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hN := h.1
  have hc := w.cutoff_pos
  have h2 : w.cutoff ^ 2 * (10:ℝ) ^ 31 ≤ (122 * 10 ^ 17) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hN (sq_nonneg w.cutoff)
    linarith
  norm_num at h2
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  intro m hm
  have hc := cutoff_le_3900 w h
  have hδ : (0:ℝ) < massGap := by unfold massGap; norm_num
  have hBle : ((⌊w.cutoff / massGap⌋₊ : ℕ) : ℝ) ≤ 39 * 10 ^ 29 := by
    have h1 : ((⌊w.cutoff / massGap⌋₊ : ℕ) : ℝ) ≤ w.cutoff / massGap :=
      Nat.floor_le (div_nonneg w.cutoff_pos.le hδ.le)
    have h2 : w.cutoff / massGap ≤ 39 * 10 ^ 29 := by
      rw [div_le_iff₀ hδ]
      unfold massGap
      norm_num
      linarith
    linarith
  have hcard : ⌊w.cutoff / massGap⌋₊ + 1 < w.numSpecies := by
    have h31 : (10:ℝ) ^ 31 ≤ (w.numSpecies : ℝ) := h.1
    have hnum : (39:ℝ) * 10 ^ 29 + 1 < 10 ^ 31 := by norm_num
    have : ((⌊w.cutoff / massGap⌋₊ : ℕ) : ℝ) + 1 < (w.numSpecies : ℝ) := by linarith
    exact_mod_cast this
  have hmono : ∀ i, m i / massGap ≤ w.cutoff / massGap := by
    intro i
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hm i).2 (inv_nonneg.mpr hδ.le)
  let f : Fin w.numSpecies → Fin (⌊w.cutoff / massGap⌋₊ + 1) :=
    fun i => ⟨⌊m i / massGap⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hmono i))⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; exact hcard)
  refine ⟨i, j, hij, ?_⟩
  have hf' : ⌊m i / massGap⌋₊ = ⌊m j / massGap⌋₊ := congrArg Fin.val hf
  have ha0 : 0 ≤ m i / massGap := div_nonneg (hm i).1 hδ.le
  have hb0 : 0 ≤ m j / massGap := div_nonneg (hm j).1 hδ.le
  have h1 := Nat.floor_le ha0
  have h2 := Nat.lt_floor_add_one (m i / massGap)
  have h3 := Nat.floor_le hb0
  have h4 := Nat.lt_floor_add_one (m j / massGap)
  rw [hf'] at h1 h2
  have hlt : |m i / massGap - m j / massGap| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
  exact hlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨i, j, hij, -⟩ := hR (fun _ => 0)
    (fun _ => ⟨le_refl _, (mkWorld 1 (by norm_num)).cutoff_pos.le⟩)
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  exact hij (Fin.ext (by omega))
