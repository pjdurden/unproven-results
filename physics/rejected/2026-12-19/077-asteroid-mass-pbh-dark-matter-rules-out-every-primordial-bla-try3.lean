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

/-- No primordial black holes exist outside the asteroid-mass window: zero PBH
mass density above 1e23 g (planetary and stellar masses) and below 1e17 g. -/
def Result (w : World) : Prop :=
  w.pbh (Set.Ioi ((10 : ℝ) ^ 23)) = 0 ∧ w.pbh (Set.Iio ((10 : ℝ) ^ 17)) = 0

-- @@ Proof
open MeasureTheory

lemma lifetime_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lifetime a ≤ lifetime b := by
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hK : 0 ≤ 5120 * Real.pi * GNewton ^ 2 := by unfold GNewton; positivity
  have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
  have hnum : 5120 * Real.pi * GNewton ^ 2 * a ^ 3
      ≤ 5120 * Real.pi * GNewton ^ 2 * b ^ 3 :=
    mul_le_mul_of_nonneg_left h3 hK
  unfold lifetime
  exact div_le_div_of_nonneg_right hnum hden.le

lemma lifetime_ge_heavy : tUniverse ≤ lifetime ((10 : ℝ) ^ 30) :=
  le_trans lifetime_ge (lifetime_mono (by positivity) (by norm_num))

/-- All dark matter in PBHs of mass 1e30 g. -/
def heavyWorld : World where
  ρDM := 1
  ρDM_pos := one_pos
  pbh := Measure.dirac ((10 : ℝ) ^ 30)
  pbh_le_DM := by simp
  pbh_pos_mass := by
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_Iic.mp h) (by norm_num)
  pbh_survive := by
    have hsub : {M : ℝ | 0 < M ∧ lifetime M < tUniverse} ⊆ ({(10 : ℝ) ^ 30}ᶜ) := by
      intro M hM hEq
      rw [Set.mem_singleton_iff] at hEq
      rw [hEq] at hM
      exact absurd hM.2 (not_lt.mpr lifetime_ge_heavy)
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_singleton _) h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hA : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :=
    measurableSet_Icc
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    have hsum := measure_add_measure_compl (μ := w.pbh) hA
    unfold Hypothesis at h
    rw [h] at hsum
    have hle : ENNReal.ofReal w.ρDM
          + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
        ≤ ENNReal.ofReal w.ρDM + 0 := by
      rw [add_zero, hsum]
      exact w.pbh_le_DM
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle)
  constructor
  · refine measure_mono_null ?_ hc
    intro M hM
    rw [Set.mem_compl_iff]
    intro hM'
    exact absurd (Set.mem_Icc.mp hM').2 (not_le.mpr (Set.mem_Ioi.mp hM))
  · refine measure_mono_null ?_ hc
    intro M hM
    rw [Set.mem_compl_iff]
    intro hM'
    exact absurd (Set.mem_Icc.mp hM').1 (not_le.mpr (Set.mem_Iio.mp hM))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨heavyWorld, ?_⟩
  intro h
  have hm : ((10 : ℝ) ^ 30) ∈ Set.Ioi ((10 : ℝ) ^ 23) := by
    rw [Set.mem_Ioi]; norm_num
  have h1 := h.1
  change Measure.dirac ((10 : ℝ) ^ 30) (Set.Ioi ((10 : ℝ) ^ 23)) = 0 at h1
  rw [Measure.dirac_apply_of_mem hm] at h1
  exact one_ne_zero h1
