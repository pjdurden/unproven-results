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
/-- All PBH dark matter is in black holes with horizon below one micron, and
black holes with horizon of at least one micron carry no mass density. -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4} = ENNReal.ofReal w.ρDM ∧
  w.pbh {M : ℝ | 1 / 10 ^ 4 ≤ schwarzschildRadius M} = 0

-- @@ Proof
open MeasureTheory

lemma rs_small {M : ℝ} (h : M ≤ (10 : ℝ) ^ 23) :
    schwarzschildRadius M < 1 / 10 ^ 4 := by
  unfold schwarzschildRadius GNewton cLight
  rw [div_lt_iff₀ (by positivity)]
  norm_num at h ⊢
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  have hsub1 : Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)
      ⊆ {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4} :=
    fun M hM => rs_small hM.2
  have hge : ENNReal.ofReal w.ρDM
      ≤ w.pbh {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4} := by
    rw [← hH]
    exact measure_mono hsub1
  have hle : w.pbh {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4}
      ≤ ENNReal.ofReal w.ρDM :=
    (measure_mono (Set.subset_univ _)).trans w.pbh_le_DM
  refine ⟨le_antisymm hle hge, ?_⟩
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hH]
    exact ENNReal.ofReal_ne_top
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, hH]
    exact tsub_eq_zero_of_le w.pbh_le_DM
  refine measure_mono_null ?_ hc
  intro M hM
  rw [Set.mem_compl_iff]
  intro hIcc
  exact absurd (rs_small hIcc.2) (not_lt.mpr hM)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have h1 := h.1
  change (0 : Measure ℝ) {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4}
      = ENNReal.ofReal 1 at h1
  simp at h1
