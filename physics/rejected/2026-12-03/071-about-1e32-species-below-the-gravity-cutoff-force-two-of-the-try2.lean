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
/-- For every assignment of masses (in GeV) to the gravitationally coupled species,
with each mass between 0 and the quantum-gravity cutoff, two distinct species
have masses differing by less than 1e-24 GeV (that is, 1e-15 eV). -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < 1 / 10 ^ 24

-- @@ Proof
lemma cutoff_lt (w : World) (h : Hypothesis w) : w.cutoff < 4000 := by
  have hb := w.species_bound
  rw [w.planck_val] at hb
  have hc := w.cutoff_pos
  have h1 := h.1
  have hsq : 0 ≤ w.cutoff ^ 2 := sq_nonneg _
  have key : w.cutoff ^ 2 * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul_of_nonneg_left h1 hsq
  have hL2 : w.cutoff ^ 2 < 4000 ^ 2 := by nlinarith
  nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h m hm
  have hL := cutoff_lt w h
  have hcard : 4 * 10 ^ 27 < w.numSpecies := by
    have h1 : (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ) := h.1
    have h2 : ((4 * 10 ^ 27 : ℕ) : ℝ) < (w.numSpecies : ℝ) := by
      push_cast
      have h3 : (4 * 10 ^ 27 : ℝ) < 10 ^ 31 := by norm_num
      linarith
    exact_mod_cast h2
  have hbound : ∀ i, ⌊m i * 10 ^ 24⌋₊ < 4 * 10 ^ 27 := by
    intro i
    have h0 : 0 ≤ m i * 10 ^ 24 := mul_nonneg (hm i).1 (by positivity)
    rw [Nat.floor_lt h0]
    have hmi := (hm i).2
    have hp : (0 : ℝ) < 10 ^ 24 := by positivity
    have hlt : m i * 10 ^ 24 < 4000 * 10 ^ 24 := by nlinarith
    push_cast
    nlinarith
  let g : Fin w.numSpecies → Fin (4 * 10 ^ 27) := fun i => ⟨⌊m i * 10 ^ 24⌋₊, hbound i⟩
  have hc : Fintype.card (Fin (4 * 10 ^ 27)) < Fintype.card (Fin w.numSpecies) := by
    simp only [Fintype.card_fin]
    exact hcard
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  refine ⟨i, j, hij, ?_⟩
  have hk : ⌊m i * 10 ^ 24⌋₊ = ⌊m j * 10 ^ 24⌋₊ := congrArg Fin.val hg
  have ha0 : 0 ≤ m i * 10 ^ 24 := mul_nonneg (hm i).1 (by positivity)
  have hb0 : 0 ≤ m j * 10 ^ 24 := mul_nonneg (hm j).1 (by positivity)
  have a1 := Nat.floor_le ha0
  have a2 := Nat.lt_floor_add_one (m i * 10 ^ 24)
  have b1 := Nat.floor_le hb0
  have b2 := Nat.lt_floor_add_one (m j * 10 ^ 24)
  rw [hk] at a1 a2
  have hp : (0 : ℝ) < 10 ^ 24 := by positivity
  rw [abs_sub_lt_iff, lt_div_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  intro hR
  obtain ⟨i, j, hij, -⟩ := hR (fun _ => 0)
    (fun _ => ⟨le_refl 0, (mkWorld 1 (by norm_num)).cutoff_pos.le⟩)
  have key : ∀ a b : Fin (mkWorld 1 (by norm_num)).numSpecies, a = b :=
    fun a b => Subsingleton.elim (α := Fin 1) a b
  exact hij (key i j)
