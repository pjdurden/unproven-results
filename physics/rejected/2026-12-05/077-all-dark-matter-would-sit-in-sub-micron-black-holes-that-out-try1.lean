-- @@ Hyp
open MeasureTheory

/-! Physical constants (CGS units). -/
/-- Newton's constant, cm^3 g^-1 s^-2. -/
def GNewton : ℝ := 6674 / 10 ^ 11
/-- Speed of light, cm s^-1. -/
def cLight : ℝ := 2998 * 10 ^ 7
/-- Reduced Planck constant, erg s. -/
def hbar : ℝ := 10546 / 10 ^ 31
/-- Present age of the universe, s. -/
def tUniverse : ℝ := 435 * 10 ^ 15

/-- Schwarzschild radius (cm) of a black hole of mass `M` grams. -/
def schwarzschildRadius (M : ℝ) : ℝ := 2 * GNewton * M / cLight ^ 2

/-- Hawking evaporation lifetime (s) of a black hole of mass `M` grams. -/
def lifetime (M : ℝ) : ℝ :=
  5120 * Real.pi * GNewton ^ 2 * M ^ 3 / (hbar * cLight ^ 4)

/-- A cosmological world: the dark-matter density, plus the mass function of
primordial black holes. `pbh S` is the mass density (g cm^-3) held in PBHs whose
individual masses (in grams) lie in `S`. -/
structure World : Type where
  /-- Cosmological dark-matter mass density. -/
  ρDM : ℝ
  ρDM_pos : 0 < ρDM
  /-- PBH mass density, spread over individual BH mass in grams. -/
  pbh : Measure ℝ
  /-- PBHs are part of the dark matter: their density can't be more than the total. -/
  pbh_le_DM : pbh Set.univ ≤ ENNReal.ofReal ρDM
  /-- Black-hole masses are positive. -/
  pbh_pos_mass : pbh (Set.Iic 0) = 0
  /-- Hawking evaporation: PBHs whose lifetime is shorter than the age of the
  universe are gone today. -/
  pbh_survive : pbh {M : ℝ | 0 < M ∧ lifetime M < tUniverse} = 0

/-- The claim: all of the dark matter is primordial black holes with individual
masses between 1e17 g and 1e23 g. -/
def Hypothesis (w : World) : Prop :=
  w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM

lemma lifetime_ge : tUniverse ≤ lifetime ((10 : ℝ) ^ 20) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 20) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 20) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

/-- All dark matter in PBHs of mass 1e20 g. -/
def pointWorld : World where
  ρDM := 1
  ρDM_pos := one_pos
  pbh := Measure.dirac ((10 : ℝ) ^ 20)
  pbh_le_DM := by simp
  pbh_pos_mass := by
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_Iic.mp h) (by norm_num)
  pbh_survive := by
    have hsub : {M : ℝ | 0 < M ∧ lifetime M < tUniverse} ⊆ ({(10 : ℝ) ^ 20}ᶜ) := by
      intro M hM hEq
      rw [Set.mem_singleton_iff] at hEq
      rw [hEq] at hM
      exact absurd hM.2 (not_lt.mpr lifetime_ge)
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_singleton _) h

/-- No PBHs at all. -/
def emptyWorld : World where
  ρDM := 1
  ρDM_pos := one_pos
  pbh := 0
  pbh_le_DM := by simp
  pbh_pos_mass := by simp
  pbh_survive := by simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨pointWorld, ?_⟩
  have hm : ((10 : ℝ) ^ 20) ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    ⟨by norm_num, by norm_num⟩
  show Measure.dirac ((10 : ℝ) ^ 20) (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      = ENNReal.ofReal 1
  rw [Measure.dirac_apply_of_mem hm, ENNReal.ofReal_one]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨emptyWorld, ?_⟩
  show ¬ (0 : Measure ℝ) (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal 1
  simp

-- @@ Stmt
/-- PBH masses that will survive at least 10^8 present ages of the universe
and have a Schwarzschild radius below one micron. -/
def stableMicroSet : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧ schwarzschildRadius M < 1 / (10 : ℝ) ^ 4}

/-- All dark matter is in black holes outliving 10^8 cosmic ages and smaller than a micron. -/
def Result (w : World) : Prop :=
  w.pbh stableMicroSet = ENNReal.ofReal w.ρDM

-- @@ Proof
open MeasureTheory

lemma lifetime_big (M : ℝ) (h : (10 : ℝ) ^ 17 ≤ M) :
    (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hMpos : 0 ≤ M := le_trans (by positivity) h
  unfold lifetime
  rw [le_div_iff₀ hden]
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have key : (10 : ℝ) ^ 8 * tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hG : 0 ≤ 5120 * GNewton ^ 2 := by unfold GNewton; positivity
  have h1 : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 ≤ 5120 * GNewton ^ 2 * M ^ 3 * 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 hG) (by norm_num)
  have h2 : 5120 * GNewton ^ 2 * M ^ 3 * 3 ≤ 5120 * GNewton ^ 2 * M ^ 3 * Real.pi :=
    mul_le_mul_of_nonneg_left hπ (mul_nonneg hG (pow_nonneg hMpos 3))
  have h3 : 5120 * Real.pi * GNewton ^ 2 * M ^ 3 = 5120 * GNewton ^ 2 * M ^ 3 * Real.pi := by
    ring
  rw [h3]
  linarith [key, h1, h2]

lemma radius_small (M : ℝ) (h : M ≤ (10 : ℝ) ^ 23) :
    schwarzschildRadius M < 1 / (10 : ℝ) ^ 4 := by
  have hG : 0 < 2 * GNewton := by unfold GNewton; positivity
  have h1 : 2 * GNewton * M ≤ 2 * GNewton * (10 : ℝ) ^ 23 :=
    mul_le_mul_of_nonneg_left h hG.le
  have h2 : 2 * GNewton * (10 : ℝ) ^ 23 < 1 / (10 : ℝ) ^ 4 * cLight ^ 2 := by
    unfold GNewton cLight; norm_num
  unfold schwarzschildRadius
  rw [div_lt_iff₀ (by unfold cLight; positivity)]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  apply le_antisymm
  · exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans w.pbh_le_DM
  · unfold Hypothesis at h
    rw [← h]
    apply MeasureTheory.measure_mono
    intro M hM
    exact ⟨lifetime_big M hM.1, radius_small M hM.2⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  show ¬ (0 : MeasureTheory.Measure ℝ) stableMicroSet = ENNReal.ofReal 1
  simp
