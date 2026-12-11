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

/-- Number density (cm^-3) of primordial black holes: each gram of PBH density
in holes of mass `M` grams contributes `1/M` holes. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂ w.pbh

/-- The PBH number density is fixed, within six orders of magnitude, by the
dark-matter density alone. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17)

-- @@ Proof
open MeasureTheory

lemma univ_eq (w : World) (h : Hypothesis w) :
    w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
  apply le_antisymm w.pbh_le_DM
  rw [← h]
  exact measure_mono (Set.subset_univ _)

lemma ae_mem (w : World) (h : Hypothesis w) :
    ∀ᵐ M ∂ w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
  have hI : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :=
    measurableSet_Icc
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [h]; exact ENNReal.ofReal_ne_top
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl hI hfin, univ_eq w h, h, tsub_self]
  filter_upwards [mem_ae_iff.2 hc] with M hM
  exact hM

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hae := ae_mem w h
  have huniv := univ_eq w h
  constructor
  · calc ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23)
          = ∫⁻ _M, ENNReal.ofReal (1 / (10 : ℝ) ^ 23) ∂ w.pbh := by
            rw [lintegral_const, huniv,
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 23)]
            congr 1; ring
      _ ≤ numberDensity w := by
            unfold numberDensity
            apply lintegral_mono_ae
            filter_upwards [hae] with M hM
            apply ENNReal.ofReal_le_ofReal
            have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM.1
            exact one_div_le_one_div_of_le hMpos hM.2
  · calc numberDensity w
          ≤ ∫⁻ _M, ENNReal.ofReal (1 / (10 : ℝ) ^ 17) ∂ w.pbh := by
            unfold numberDensity
            apply lintegral_mono_ae
            filter_upwards [hae] with M hM
            apply ENNReal.ofReal_le_ofReal
            exact one_div_le_one_div_of_le (by positivity) hM.1
      _ = ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17) := by
            rw [lintegral_const, huniv,
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 17)]
            congr 1; ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, _⟩
  have h0 : numberDensity emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (1 / M) ∂ (0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [hρ] at h1
  norm_num at h1
