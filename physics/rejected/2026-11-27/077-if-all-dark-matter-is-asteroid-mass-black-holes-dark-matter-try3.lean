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

/-- Fractional Hawking mass-loss rate (s^-1) of a black hole of mass `M`:
for `lifetime M = K M^3`, `-dM/dt / M = 1 / (3 * lifetime M)`. -/
def evapRate (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Rate (g cm^-3 s^-1) at which the PBH population converts mass into
Hawking radiation. -/
def massLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (evapRate M) ∂ w.pbh

/-- The dark matter decays: it loses between 1e-45 and 1e-26 of its mass
density per second to Hawking radiation. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 45) ≤ massLossRate w ∧
    massLossRate w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 26)

-- @@ Proof
open MeasureTheory

lemma three_lifetime_le {M : ℝ} (h0 : 0 ≤ M) (h : M ≤ (10 : ℝ) ^ 23) :
    3 * lifetime M ≤ 10 ^ 45 := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hM3 : M ^ 3 ≤ ((10 : ℝ) ^ 23) ^ 3 := pow_le_pow_left₀ h0 h 3
  have hM3' : 0 ≤ M ^ 3 := pow_nonneg h0 3
  have hG : 0 ≤ GNewton ^ 2 := sq_nonneg _
  have key : 3 * (5120 * 4 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3)
      ≤ 10 ^ 45 * (hbar * cLight ^ 4) := by
    unfold GNewton hbar cLight; norm_num
  have hpm : Real.pi * M ^ 3 ≤ 4 * ((10 : ℝ) ^ 23) ^ 3 :=
    mul_le_mul hπ hM3 hM3' (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hpm hG
  unfold lifetime
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith [h2, key]

lemma le_three_lifetime {M : ℝ} (h : (10 : ℝ) ^ 17 ≤ M) :
    10 ^ 26 ≤ 3 * lifetime M := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have hG : 0 ≤ GNewton ^ 2 := sq_nonneg _
  have key : 10 ^ 26 * (hbar * cLight ^ 4)
      ≤ 3 * (5120 * 3 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3) := by
    unfold GNewton hbar cLight; norm_num
  have hpm : 3 * ((10 : ℝ) ^ 17) ^ 3 ≤ Real.pi * M ^ 3 :=
    mul_le_mul hπ hM3 (by positivity) Real.pi_pos.le
  have h2 := mul_le_mul_of_nonneg_left hpm hG
  unfold lifetime
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith [h2, key]

lemma evapRate_bounds {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    1 / 10 ^ 45 ≤ evapRate M ∧ evapRate M ≤ 1 / 10 ^ 26 := by
  have h0 : 0 ≤ M := le_trans (by positivity) hM.1
  have hup := three_lifetime_le h0 hM.2
  have hlo := le_three_lifetime hM.1
  have hpos : 0 < 3 * lifetime M := lt_of_lt_of_le (by positivity) hlo
  unfold evapRate
  exact ⟨one_div_le_one_div_of_le hpos hup,
    one_div_le_one_div_of_le (by positivity) hlo⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [h']; exact ENNReal.ofReal_ne_top
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
    refine le_antisymm w.pbh_le_DM ?_
    rw [← h']
    exact measure_mono (Set.subset_univ _)
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, huniv, h', tsub_self]
  have hae : ∀ᵐ M ∂ w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]; exact hcompl
  have hlow : ∀ᵐ M ∂ w.pbh,
      ENNReal.ofReal (1 / 10 ^ 45) ≤ ENNReal.ofReal (evapRate M) :=
    hae.mono fun M hM => ENNReal.ofReal_le_ofReal (evapRate_bounds hM).1
  have hup : ∀ᵐ M ∂ w.pbh,
      ENNReal.ofReal (evapRate M) ≤ ENNReal.ofReal (1 / 10 ^ 26) :=
    hae.mono fun M hM => ENNReal.ofReal_le_ofReal (evapRate_bounds hM).2
  unfold Result massLossRate
  constructor
  · calc ENNReal.ofReal (w.ρDM / 10 ^ 45)
        = ∫⁻ _, ENNReal.ofReal (1 / 10 ^ 45) ∂ w.pbh := by
          rw [lintegral_const, huniv,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 45)]
          congr 1; ring
      _ ≤ ∫⁻ M, ENNReal.ofReal (evapRate M) ∂ w.pbh := lintegral_mono_ae hlow
  · calc ∫⁻ M, ENNReal.ofReal (evapRate M) ∂ w.pbh
        ≤ ∫⁻ _, ENNReal.ofReal (1 / 10 ^ 26) ∂ w.pbh := lintegral_mono_ae hup
      _ = ENNReal.ofReal (w.ρDM / 10 ^ 26) := by
          rw [lintegral_const, huniv,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 26)]
          congr 1; ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have hp : emptyWorld.pbh = 0 := rfl
  have hr : emptyWorld.ρDM = 1 := rfl
  unfold massLossRate at h1
  rw [hp, hr, lintegral_zero_measure] at h1
  have hpos : (0 : ℝ) < 1 / 10 ^ 45 := by positivity
  exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hpos))
