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
/-- Mass resolution 4e-28 GeV (that is, 4e-19 eV). -/
def massGap : ℝ := 4 / 10 ^ 28

/-- Whenever all species have masses in `[0, Λ]` (the species counted by the
species bound), two distinct species have masses closer than `massGap`. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massGap

-- @@ Proof
lemma cutoff_lt (w : World) (h : Hypothesis w) : w.cutoff < 3900 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  have hN := h.1
  by_contra hcon
  push_neg at hcon
  have h1 : (3900:ℝ) ^ 2 ≤ w.cutoff ^ 2 := by nlinarith
  have h2 : (3900:ℝ) ^ 2 * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul h1 hN (by positivity) (by positivity)
  rw [hb] at h2
  norm_num at h2

lemma close_of_floor_eq {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a / δ⌋₊ = ⌊b / δ⌋₊) : |a - b| < δ := by
  have h1 := Nat.floor_le (div_nonneg ha hδ.le)
  have h2 := Nat.lt_floor_add_one (a / δ)
  have h3 := Nat.floor_le (div_nonneg hb hδ.le)
  have h4 := Nat.lt_floor_add_one (b / δ)
  rw [h] at h1 h2
  have key : |a / δ - b / δ| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at key
  exact key

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h m hm
  have hΛ := cutoff_lt w h
  have hδ : (0:ℝ) < massGap := by unfold massGap; norm_num
  have hδ' : (0:ℝ) ≤ massGap := hδ.le
  have hKN : ⌊w.cutoff / massGap⌋₊ + 1 < w.numSpecies := by
    have hfl : (⌊w.cutoff / massGap⌋₊ : ℝ) ≤ w.cutoff / massGap :=
      Nat.floor_le (div_nonneg w.cutoff_pos.le hδ.le)
    have hq : w.cutoff / massGap < 3900 / massGap := by gcongr
    have h39 : (3900:ℝ) / massGap = 975 * 10 ^ 28 := by unfold massGap; norm_num
    have hN := h.1
    have hlt : ((⌊w.cutoff / massGap⌋₊ + 1 : ℕ) : ℝ) < (w.numSpecies : ℝ) := by
      push_cast; linarith
    exact_mod_cast hlt
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin w.numSpecies)),
      (fun i => ⌊m i / massGap⌋₊) i ∈ Finset.range (⌊w.cutoff / massGap⌋₊ + 1) := by
    intro i _
    simp only [Finset.mem_range]
    have hle : ⌊m i / massGap⌋₊ ≤ ⌊w.cutoff / massGap⌋₊ := by
      apply Nat.floor_le_floor
      have := (hm i).2
      gcongr
    omega
  have hcard : (Finset.range (⌊w.cutoff / massGap⌋₊ + 1)).card
      < (Finset.univ : Finset (Fin w.numSpecies)).card := by
    simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin]
    exact hKN
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  exact ⟨i, j, hij, close_of_floor_eq hδ (hm i).1 (hm j).1 heq⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro h
  obtain ⟨i, j, hij, _⟩ := h (fun _ => 0)
    (fun _ => ⟨le_refl 0, (mkWorld 1 (by norm_num)).cutoff_pos.le⟩)
  apply hij
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  exact Fin.ext (by omega)
