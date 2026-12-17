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

/-- Hawking power per unit volume (erg s^-1 cm^-3) emitted by the PBH population:
a hole of mass `M` radiates `M c^2 / (3 lifetime M)`, i.e. `c^2/(3 lifetime M)` per gram. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh

/-- The dark matter emits Hawking radiation: its emissivity is between 2e-24 and 4e-6
erg s^-1 per gram of dark matter. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM) ≤ hawkingEmissivity w ∧
    hawkingEmissivity w ≤ ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM)

-- @@ Proof
open MeasureTheory

lemma life_pos (M : ℝ) (h0 : 0 < M) : 0 < lifetime M := by
  unfold lifetime GNewton hbar cLight
  exact div_pos (mul_pos (by positivity) (pow_pos h0 3)) (by positivity)

lemma life_le (M : ℝ) (h0 : 0 < M) (h : M ≤ (10 : ℝ) ^ 23) :
    lifetime M ≤ 14 * 10 ^ 43 := by
  unfold lifetime GNewton hbar cLight
  rw [div_le_iff₀ (by positivity)]
  have hM3 : M ^ 3 ≤ ((10 : ℝ) ^ 23) ^ 3 := pow_le_pow_left₀ h0.le h 3
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  calc 5120 * Real.pi * (6674 / 10 ^ 11 : ℝ) ^ 2 * M ^ 3
      ≤ 5120 * 4 * (6674 / 10 ^ 11 : ℝ) ^ 2 * ((10 : ℝ) ^ 23) ^ 3 := by gcongr
    _ ≤ 14 * 10 ^ 43 * (10546 / 10 ^ 31 * (2998 * 10 ^ 7) ^ 4) := by norm_num

lemma le_life (M : ℝ) (h : (10 : ℝ) ^ 17 ≤ M) : 75 * 10 ^ 24 ≤ lifetime M := by
  unfold lifetime GNewton hbar cLight
  rw [le_div_iff₀ (by positivity)]
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have hπ : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  calc (75 * 10 ^ 24 : ℝ) * (10546 / 10 ^ 31 * (2998 * 10 ^ 7) ^ 4)
      ≤ 5120 * 3 * (6674 / 10 ^ 11 : ℝ) ^ 2 * ((10 : ℝ) ^ 17) ^ 3 := by norm_num
    _ ≤ 5120 * Real.pi * (6674 / 10 ^ 11 : ℝ) ^ 2 * M ^ 3 := by gcongr

lemma cLight_sq : cLight ^ 2 = 8988004 * 10 ^ 14 := by unfold cLight; norm_num

lemma power_lower {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    2 / 10 ^ 24 ≤ cLight ^ 2 / (3 * lifetime M) := by
  have h0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have hL := life_le M h0 hM.2
  have hp := life_pos M h0
  rw [le_div_iff₀ (by linarith), cLight_sq]
  linarith

lemma power_upper {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    cLight ^ 2 / (3 * lifetime M) ≤ 4 / 10 ^ 6 := by
  have hL := le_life M hM.1
  rw [div_le_iff₀ (by linarith), cLight_sq]
  linarith

lemma compl_null (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have hle : w.pbh Set.univ ≤ w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := by
    unfold Hypothesis at h
    rw [h]; exact w.pbh_le_DM
  have hsum := measure_add_measure_compl (μ := w.pbh)
    (measurableSet_Icc (a := (10 : ℝ) ^ 17) (b := (10 : ℝ) ^ 23))
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    unfold Hypothesis at h
    rw [h]; exact ENNReal.ofReal_ne_top
  have hh : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) + 0 := by
    rw [add_zero, hsum]; exact hle
  exact le_antisymm (ENNReal.le_of_add_le_add_left hfin hh) zero_le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    mem_ae_iff.2 (compl_null w h)
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  unfold Result hawkingEmissivity
  constructor
  · calc ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM)
        = ENNReal.ofReal (2 / 10 ^ 24)
            * w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := by
          rw [ENNReal.ofReal_mul (by norm_num), h']
      _ ≤ ENNReal.ofReal (2 / 10 ^ 24) * w.pbh Set.univ :=
          mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
      _ = ∫⁻ _, ENNReal.ofReal (2 / 10 ^ 24) ∂w.pbh := (lintegral_const _).symm
      _ ≤ ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (power_lower hM))
  · calc ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh
        ≤ ∫⁻ _, ENNReal.ofReal (4 / 10 ^ 6) ∂w.pbh :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (power_upper hM))
      _ = ENNReal.ofReal (4 / 10 ^ 6) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (4 / 10 ^ 6) * ENNReal.ofReal w.ρDM :=
          mul_le_mul_of_nonneg_left w.pbh_le_DM zero_le
      _ = ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM) := (ENNReal.ofReal_mul (by norm_num)).symm

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun hR => ?_⟩
  have h0 : hawkingEmissivity emptyWorld = 0 := by
    unfold hawkingEmissivity
    exact lintegral_zero_measure _
  have h1 := hR.1
  rw [h0] at h1
  have hpos : 0 < ENNReal.ofReal (2 / 10 ^ 24 * emptyWorld.ρDM) :=
    ENNReal.ofReal_pos.mpr (by show (0 : ℝ) < 2 / 10 ^ 24 * 1; norm_num)
  exact absurd h1 (not_le.mpr hpos)
