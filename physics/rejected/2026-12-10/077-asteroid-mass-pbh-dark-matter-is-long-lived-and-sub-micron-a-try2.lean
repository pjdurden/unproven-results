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
open MeasureTheory

/-- Masses (g) of black holes that survive at least 10^8 present ages of the
universe and whose Schwarzschild radius is below 2e-5 cm (0.2 micrometres). -/
def longLivedCompact : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧ schwarzschildRadius M < 2 / (10 : ℝ) ^ 5}

/-- The whole dark-matter density is held in black holes that outlive 10^8 ages
of the universe and are smaller than 0.2 micrometres. -/
def Result (w : World) : Prop :=
  w.pbh longLivedCompact = ENNReal.ofReal w.ρDM

-- @@ Proof
open MeasureTheory

lemma lifetime_big {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) :
    (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ 17 := by positivity
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ h0 hM 3
  have hM3nn : 0 ≤ M ^ 3 := le_trans (by positivity) hM3
  have hG : 0 ≤ 5120 * GNewton ^ 2 := by positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : (10 : ℝ) ^ 8 * tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have h1 : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3
      ≤ 5120 * GNewton ^ 2 * M ^ 3 := mul_le_mul_of_nonneg_left hM3 hG
  have hMpos : 0 ≤ 5120 * GNewton ^ 2 * M ^ 3 := mul_nonneg hG hM3nn
  have h2 := mul_le_mul_of_nonneg_left hπ hMpos
  nlinarith [key, h1, h2]

lemma rs_small {M : ℝ} (hM : M ≤ (10 : ℝ) ^ 23) :
    schwarzschildRadius M < 2 / (10 : ℝ) ^ 5 := by
  have hc : 0 < cLight ^ 2 := by unfold cLight; positivity
  unfold schwarzschildRadius
  rw [div_lt_iff₀ hc]
  have hG : 0 ≤ 2 * GNewton := by unfold GNewton; positivity
  have h1 : 2 * GNewton * M ≤ 2 * GNewton * (10 : ℝ) ^ 23 :=
    mul_le_mul_of_nonneg_left hM hG
  have h2 : 2 * GNewton * (10 : ℝ) ^ 23 < 2 / (10 : ℝ) ^ 5 * cLight ^ 2 := by
    unfold GNewton cLight; norm_num
  linarith

lemma window_sub :
    Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) ⊆ longLivedCompact := by
  intro M hM
  exact ⟨lifetime_big hM.1, rs_small hM.2⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  apply le_antisymm
  · exact (measure_mono (Set.subset_univ _)).trans w.pbh_le_DM
  · unfold Hypothesis at h
    rw [← h]
    exact measure_mono window_sub

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  show ¬ (0 : Measure ℝ) longLivedCompact = ENNReal.ofReal 1
  simp
