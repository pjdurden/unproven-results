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

/-- Hawking mass-loss rate (g s^-1) of a black hole of mass `M` grams,
|dM/dt| = ħ c^4 / (15360 π G^2 M^2); integrating it gives `lifetime`. -/
def massLossRate (M : ℝ) : ℝ :=
  hbar * cLight ^ 4 / (15360 * Real.pi * GNewton ^ 2 * M ^ 2)

/-- Mass density (g cm^-3) radiated away by the PBH population through Hawking
emission during one present age of the universe, at the current rate. -/
def evaporatedDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (tUniverse * massLossRate M / M) ∂w.pbh

def Result (w : World) : Prop :=
  evaporatedDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)

-- @@ Proof
open MeasureTheory

lemma GNewton_pos : 0 < GNewton := by unfold GNewton; norm_num

lemma den_pos (M : ℝ) (hM : 0 < M) :
    0 < 15360 * Real.pi * GNewton ^ 2 * M ^ 2 * M :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (pow_pos GNewton_pos 2)) (pow_pos hM 2)) hM

lemma frac_le (M : ℝ) (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    tUniverse * massLossRate M / M ≤ 1 / 10 ^ 8 := by
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM.1
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM.1 3
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have key : tUniverse * (hbar * cLight ^ 4) * 10 ^ 8
      ≤ 15360 * GNewton ^ 2 * (3 * ((10 : ℝ) ^ 17) ^ 3) := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hc : 0 ≤ 15360 * GNewton ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hπ hM3 (by positivity) Real.pi_pos.le) hc
  unfold massLossRate
  rw [mul_div_assoc', div_div, div_le_div_iff₀ (den_pos M hM0) (by norm_num)]
  nlinarith [key, h2]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    have hs : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :=
      measurableSet_Icc
    have hne : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
      rw [h]; exact ENNReal.ofReal_ne_top
    rw [measure_compl hs hne, h]
    exact tsub_eq_zero_of_le w.pbh_le_DM
  have hae : ∀ᵐ M ∂w.pbh, ENNReal.ofReal (tUniverse * massLossRate M / M)
      ≤ ENNReal.ofReal (1 / 10 ^ 8) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hcompl
    intro M hM hMin
    exact hM (ENNReal.ofReal_le_ofReal (frac_le M hMin))
  have hle := w.pbh_le_DM
  unfold Result evaporatedDensity
  calc ∫⁻ M, ENNReal.ofReal (tUniverse * massLossRate M / M) ∂w.pbh
      ≤ ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 8) ∂w.pbh := lintegral_mono_ae hae
    _ = ENNReal.ofReal (1 / 10 ^ 8) * w.pbh Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (1 / 10 ^ 8) * ENNReal.ofReal w.ρDM := by
      gcongr
    _ = ENNReal.ofReal (w.ρDM / 10 ^ 8) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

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

/-- All dark matter in PBHs of mass 1e16 g: they survive to today. -/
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

lemma frac_gt :
    1 / 10 ^ 8 < tUniverse * massLossRate ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16 := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have key : 4 * (15360 * (GNewton ^ 2 * (((10 : ℝ) ^ 16) ^ 2 * (10 : ℝ) ^ 16)))
      < tUniverse * (hbar * cLight ^ 4) * 10 ^ 8 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hc : 0 ≤ 15360 * (GNewton ^ 2 * (((10 : ℝ) ^ 16) ^ 2 * (10 : ℝ) ^ 16)) := by
    positivity
  have h2 := mul_le_mul_of_nonneg_right hπ hc
  unfold massLossRate
  rw [mul_div_assoc', div_div, div_lt_div_iff₀ (by norm_num) (den_pos _ (by norm_num))]
  nlinarith [key, h2]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lightWorld, ?_⟩
  intro hR
  have hval : evaporatedDensity lightWorld
      = ENNReal.ofReal (tUniverse * massLossRate ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16) := by
    show ∫⁻ M, ENNReal.ofReal (tUniverse * massLossRate M / M)
        ∂(Measure.dirac ((10 : ℝ) ^ 16)) = _
    rw [lintegral_dirac]
  have hR' : ENNReal.ofReal (tUniverse * massLossRate ((10 : ℝ) ^ 16) / (10 : ℝ) ^ 16)
      ≤ ENNReal.ofReal (1 / 10 ^ 8) := by
    rw [← hval]
    exact hR
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hR'
  linarith [frac_gt]
