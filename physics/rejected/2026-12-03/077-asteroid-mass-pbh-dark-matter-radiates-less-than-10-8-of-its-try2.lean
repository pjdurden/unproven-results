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

/-- Hawking power (erg/s) of a black hole of mass `M` grams, the power consistent
with `lifetime`: P = M c^2 / (3 * lifetime M). -/
def hawkingPower (M : ℝ) : ℝ :=
  hbar * cLight ^ 6 / (15360 * Real.pi * GNewton ^ 2 * M ^ 2)

/-- Hawking power radiated per unit volume by the PBH population:
integral of P(M)/M against the PBH mass density. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂w.pbh

/-- Dark matter loses less than 1e-8 of its rest energy per cosmic age to Hawking radiation. -/
def Result (w : World) : Prop :=
  hawkingEmissivity w ≤ ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 8 * tUniverse))

-- @@ Proof
open MeasureTheory

def window : Set ℝ := Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)

lemma point_bound (M : ℝ) (hM : (10 : ℝ) ^ 17 ≤ M) :
    hawkingPower M / M ≤ cLight ^ 2 / (10 ^ 8 * tUniverse) := by
  have h17 : (0 : ℝ) < (10 : ℝ) ^ 17 := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le h17 hM
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hG : 0 < GNewton := by unfold GNewton; norm_num
  have hc : 0 < cLight := by unfold cLight; norm_num
  have hh : 0 < hbar := by unfold hbar; norm_num
  have ht : 0 < tUniverse := by unfold tUniverse; norm_num
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := by gcongr
  have hpm : 3 * ((10 : ℝ) ^ 17) ^ 3 ≤ Real.pi * M ^ 3 :=
    mul_le_mul hπ hM3 (by positivity) Real.pi_pos.le
  have key : hbar * cLight ^ 6 * (10 ^ 8 * tUniverse)
      ≤ cLight ^ 2 * (15360 * GNewton ^ 2) * (3 * ((10 : ℝ) ^ 17) ^ 3) := by
    unfold hbar cLight tUniverse GNewton; norm_num
  have hA : 0 ≤ cLight ^ 2 * (15360 * GNewton ^ 2) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hpm hA
  have hden1 : 0 < 15360 * Real.pi * GNewton ^ 2 * M ^ 2 * M :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hG 2))
      (pow_pos hMpos 2)) hMpos
  have hden2 : 0 < (10 : ℝ) ^ 8 * tUniverse := mul_pos (by norm_num) ht
  unfold hawkingPower
  rw [div_div, div_le_div_iff₀ hden1 hden2]
  calc hbar * cLight ^ 6 * (10 ^ 8 * tUniverse)
      ≤ cLight ^ 2 * (15360 * GNewton ^ 2) * (3 * ((10 : ℝ) ^ 17) ^ 3) := key
    _ ≤ cLight ^ 2 * (15360 * GNewton ^ 2) * (Real.pi * M ^ 3) := h2
    _ = cLight ^ 2 * (15360 * Real.pi * GNewton ^ 2 * M ^ 2 * M) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.pbh window = ENNReal.ofReal w.ρDM := h
  have hmeas : MeasurableSet window := measurableSet_Icc
  have hsum := measure_add_measure_compl (μ := w.pbh) hmeas
  have hc : w.pbh windowᶜ = 0 := by
    have h1 : w.pbh window + w.pbh windowᶜ ≤ w.pbh window + 0 := by
      rw [hsum, add_zero, h']
      exact w.pbh_le_DM
    have hne : w.pbh window ≠ ⊤ := by rw [h']; exact ENNReal.ofReal_ne_top
    have h2 := ENNReal.le_of_add_le_add_left hne h1
    exact nonpos_iff_eq_zero.mp h2
  have hK : (0 : ℝ) ≤ cLight ^ 2 / (10 ^ 8 * tUniverse) :=
    div_nonneg (sq_nonneg _) (by unfold tUniverse; positivity)
  have hin : ∀ᵐ M ∂w.pbh, M ∈ window := by
    rw [ae_iff]
    exact hc
  have hae : ∀ᵐ M ∂w.pbh, ENNReal.ofReal (hawkingPower M / M)
      ≤ ENNReal.ofReal (cLight ^ 2 / (10 ^ 8 * tUniverse)) := by
    filter_upwards [hin] with M hM
    exact ENNReal.ofReal_le_ofReal (point_bound M hM.1)
  calc hawkingEmissivity w
      = ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂w.pbh := rfl
    _ ≤ ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (10 ^ 8 * tUniverse)) ∂w.pbh :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (cLight ^ 2 / (10 ^ 8 * tUniverse)) * w.pbh Set.univ :=
        lintegral_const _
    _ ≤ ENNReal.ofReal (cLight ^ 2 / (10 ^ 8 * tUniverse)) * ENNReal.ofReal w.ρDM :=
        mul_le_mul' le_rfl w.pbh_le_DM
    _ = ENNReal.ofReal (cLight ^ 2 / (10 ^ 8 * tUniverse) * w.ρDM) :=
        (ENNReal.ofReal_mul hK).symm
    _ = ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 8 * tUniverse)) := by
        congr 1; ring

lemma lifetime_ge16 : tUniverse ≤ lifetime ((10 : ℝ) ^ 16) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 16) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 16) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

/-- All dark matter in PBHs of mass 1e16 g: long-lived but too bright. -/
def lightWorld : World where
  ρDM := 1
  ρDM_pos := one_pos
  pbh := Measure.dirac ((10 : ℝ) ^ 16)
  pbh_le_DM := by simp
  pbh_pos_mass := by
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_Iic.mp h) (by norm_num)
  pbh_survive := by
    have hsub : {M : ℝ | 0 < M ∧ lifetime M < tUniverse} ⊆ ({(10 : ℝ) ^ 16}ᶜ) := by
      intro M hM hEq
      rw [Set.mem_singleton_iff] at hEq
      rw [hEq] at hM
      exact absurd hM.2 (not_lt.mpr lifetime_ge16)
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_singleton _) h

lemma bad_bound :
    cLight ^ 2 / (10 ^ 8 * tUniverse) < hawkingPower ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16 := by
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have hπ : 0 < Real.pi := Real.pi_pos
  unfold hawkingPower cLight tUniverse hbar GNewton
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hπ4, hπ]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lightWorld, ?_⟩
  intro hR
  have h1 : hawkingEmissivity lightWorld
      = ENNReal.ofReal (hawkingPower ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16) := by
    show ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂(Measure.dirac ((10 : ℝ) ^ 16)) = _
    rw [lintegral_dirac]
  have hR' : ENNReal.ofReal (hawkingPower ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16)
      ≤ ENNReal.ofReal (1 * cLight ^ 2 / (10 ^ 8 * tUniverse)) := by
    rw [← h1]; exact hR
  rw [ENNReal.ofReal_le_ofReal_iff (by unfold cLight tUniverse; positivity), one_mul] at hR'
  exact absurd hR' (not_le.mpr bad_bound)
