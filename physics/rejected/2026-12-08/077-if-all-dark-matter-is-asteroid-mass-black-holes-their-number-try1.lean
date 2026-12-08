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

/-- Number density of primordial black holes (per cm^3): mass density in each
mass bin divided by the mass of one hole. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17)

-- @@ Proof
open MeasureTheory

lemma compl_null (w : World) (hH : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have hI : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have hsum := measure_add_measure_compl (μ := w.pbh) hI
  have hle := w.pbh_le_DM
  rw [← hsum] at hle
  unfold Hypothesis at hH
  rw [hH] at hle
  have h2 : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ ENNReal.ofReal w.ρDM + 0 := by rwa [add_zero]
  have h3 := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h2
  exact nonpos_iff_eq_zero.mp h3

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hc := compl_null w hH
  have hres : w.pbh.restrict (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = w.pbh :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hc)
  unfold Hypothesis at hH
  unfold Result numberDensity
  rw [← hres]
  constructor
  · calc ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23)
          = ∫⁻ _M, ENNReal.ofReal (1 / (10 : ℝ) ^ 23)
              ∂(w.pbh.restrict (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))) := by
            rw [lintegral_const, Measure.restrict_apply_univ, hH,
              ← ENNReal.ofReal_mul (p := 1 / (10 : ℝ) ^ 23) (by positivity)]
            congr 1
            ring
      _ ≤ ∫⁻ M, ENNReal.ofReal (1 / M)
              ∂(w.pbh.restrict (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))) := by
            apply lintegral_mono_ae
            refine (ae_restrict_mem measurableSet_Icc).mono ?_
            intro M hM
            have hMpos : (0 : ℝ) < M :=
              lt_of_lt_of_le (by positivity : (0 : ℝ) < (10 : ℝ) ^ 17) hM.1
            exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hMpos hM.2)
  · calc ∫⁻ M, ENNReal.ofReal (1 / M)
              ∂(w.pbh.restrict (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)))
          ≤ ∫⁻ _M, ENNReal.ofReal (1 / (10 : ℝ) ^ 17)
              ∂(w.pbh.restrict (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))) := by
            apply lintegral_mono_ae
            refine (ae_restrict_mem measurableSet_Icc).mono ?_
            intro M hM
            exact ENNReal.ofReal_le_ofReal
              (one_div_le_one_div_of_le (by positivity) hM.1)
      _ = ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17) := by
            rw [lintegral_const, Measure.restrict_apply_univ, hH,
              ← ENNReal.ofReal_mul (p := 1 / (10 : ℝ) ^ 17) (by positivity)]
            congr 1
            ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have h0 : numberDensity emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (1 / M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  rw [h0] at h1
  have hpos : (0 : ℝ) < emptyWorld.ρDM / (10 : ℝ) ^ 23 := by
    show (0 : ℝ) < 1 / (10 : ℝ) ^ 23
    positivity
  exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hpos))
