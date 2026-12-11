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

/-- Number density of primordial black holes (holes per cm^3): the mass
density spread over individual mass `M`, divided by `M`. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂ w.pbh

/-- The number density of black holes lies between ρ_DM / 1e23 g and
ρ_DM / 1e17 g. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17)

-- @@ Proof
open MeasureTheory

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hS' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hS']; exact ENNReal.ofReal_ne_top
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, hS']
    exact tsub_eq_zero_of_le w.pbh_le_DM
  have hae : ∀ᵐ M ∂ w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]
    exact measure_mono_null (fun M hM => hM) hc
  have huniv_le : w.pbh Set.univ ≤ ENNReal.ofReal w.ρDM := w.pbh_le_DM
  have huniv_ge : ENNReal.ofReal w.ρDM ≤ w.pbh Set.univ := by
    rw [← hS']; exact measure_mono (Set.subset_univ _)
  have h17 : (0 : ℝ) < 10 ^ 17 := by positivity
  have e23 : ENNReal.ofReal (w.ρDM / 10 ^ 23)
      = ENNReal.ofReal (1 / 10 ^ 23) * ENNReal.ofReal w.ρDM := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 23)]
    congr 1; ring
  have e17 : ENNReal.ofReal (1 / 10 ^ 17) * ENNReal.ofReal w.ρDM
      = ENNReal.ofReal (w.ρDM / 10 ^ 17) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 17)]
    congr 1; ring
  constructor
  · calc ENNReal.ofReal (w.ρDM / 10 ^ 23)
          = ENNReal.ofReal (1 / 10 ^ 23) * ENNReal.ofReal w.ρDM := e23
      _ ≤ ENNReal.ofReal (1 / 10 ^ 23) * w.pbh Set.univ := by gcongr
      _ = ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 23) ∂ w.pbh := (lintegral_const _).symm
      _ ≤ numberDensity w := by
          unfold numberDensity
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          apply ENNReal.ofReal_le_ofReal
          have hMpos : 0 < M := lt_of_lt_of_le h17 hM.1
          exact one_div_le_one_div_of_le hMpos hM.2
  · calc numberDensity w
          ≤ ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 17) ∂ w.pbh := by
          unfold numberDensity
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          apply ENNReal.ofReal_le_ofReal
          exact one_div_le_one_div_of_le h17 hM.1
      _ = ENNReal.ofReal (1 / 10 ^ 17) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (1 / 10 ^ 17) * ENNReal.ofReal w.ρDM := by gcongr
      _ = ENNReal.ofReal (w.ρDM / 10 ^ 17) := e17

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have h1 : ENNReal.ofReal (1 / 10 ^ 23)
      ≤ ∫⁻ M, ENNReal.ofReal (1 / M) ∂ (0 : Measure ℝ) := h.1
  rw [lintegral_zero_measure] at h1
  have hpos : (0 : ℝ) < 1 / 10 ^ 23 := by norm_num
  exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hpos))
