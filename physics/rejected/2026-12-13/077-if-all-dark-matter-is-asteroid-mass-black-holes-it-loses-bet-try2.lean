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

/-- Hawking mass-loss rate per gram (s^-1) of a black hole of mass `M`:
since lifetime scales as M^3, dM/dt = -M / (3 * lifetime M). -/
def massLossRatePerGram (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Total Hawking mass-loss rate density of the PBH population, g cm^-3 s^-1. -/
def evapRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (massLossRatePerGram M) ∂w.pbh

/-- The dark matter loses mass to Hawking radiation at a rate between
1e-46 and 1e-26 of its density per second. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 46) ≤ evapRate w ∧
    evapRate w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 26)

-- @@ Proof
open MeasureTheory

def hawkK : ℝ := 5120 * GNewton ^ 2 / (hbar * cLight ^ 4)

lemma hawkK_pos : 0 < hawkK := by
  unfold hawkK GNewton hbar cLight; positivity

lemma lifetime_eq' (M : ℝ) : lifetime M = Real.pi * hawkK * M ^ 3 := by
  unfold lifetime hawkK; ring

lemma three_lifetime_lower {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) :
    (10 : ℝ) ^ 26 ≤ 3 * lifetime M := by
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM 3
  have h1 : 3 * ((10 : ℝ) ^ 17) ^ 3 ≤ Real.pi * M ^ 3 :=
    mul_le_mul (le_of_lt Real.pi_gt_three) hM3 (by positivity) Real.pi_pos.le
  have h2 := mul_le_mul_of_nonneg_left h1
    (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) hawkK_pos))
  have hnum : (10 : ℝ) ^ 26 ≤ 3 * hawkK * (3 * ((10 : ℝ) ^ 17) ^ 3) := by
    unfold hawkK GNewton hbar cLight; norm_num
  rw [lifetime_eq']
  calc (10 : ℝ) ^ 26 ≤ 3 * hawkK * (3 * ((10 : ℝ) ^ 17) ^ 3) := hnum
    _ ≤ 3 * hawkK * (Real.pi * M ^ 3) := h2
    _ = 3 * (Real.pi * hawkK * M ^ 3) := by ring

lemma three_lifetime_upper {M : ℝ} (h0 : 0 ≤ M) (hM : M ≤ (10 : ℝ) ^ 23) :
    3 * lifetime M ≤ (10 : ℝ) ^ 46 := by
  have hM3 : M ^ 3 ≤ ((10 : ℝ) ^ 23) ^ 3 := pow_le_pow_left₀ h0 hM 3
  have h1 : Real.pi * M ^ 3 ≤ 4 * ((10 : ℝ) ^ 23) ^ 3 :=
    mul_le_mul Real.pi_le_four hM3 (by positivity) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1
    (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) hawkK_pos))
  have hnum : 3 * hawkK * (4 * ((10 : ℝ) ^ 23) ^ 3) ≤ (10 : ℝ) ^ 46 := by
    unfold hawkK GNewton hbar cLight; norm_num
  rw [lifetime_eq']
  calc 3 * (Real.pi * hawkK * M ^ 3) = 3 * hawkK * (Real.pi * M ^ 3) := by ring
    _ ≤ 3 * hawkK * (4 * ((10 : ℝ) ^ 23) ^ 3) := h2
    _ ≤ (10 : ℝ) ^ 46 := hnum

lemma rate_lower {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    (1 : ℝ) / 10 ^ 46 ≤ massLossRatePerGram M := by
  have h0 : 0 ≤ M := le_trans (by positivity) hM.1
  have hl := three_lifetime_lower hM.1
  have hpos : 0 < 3 * lifetime M := lt_of_lt_of_le (by positivity) hl
  unfold massLossRatePerGram
  exact one_div_le_one_div_of_le hpos (three_lifetime_upper h0 hM.2)

lemma rate_upper {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    massLossRatePerGram M ≤ (1 : ℝ) / 10 ^ 26 := by
  unfold massLossRatePerGram
  exact one_div_le_one_div_of_le (by positivity) (three_lifetime_lower hM.1)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  have hSm : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have hsum := measure_union (μ := w.pbh)
    (disjoint_compl_right (a := Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))) hSm.compl
  rw [Set.union_compl_self, hw] at hsum
  have hle : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ ENNReal.ofReal w.ρDM + 0 := by
    rw [add_zero, ← hsum]; exact w.pbh_le_DM
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hle)
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]; exact hc
  constructor
  · have e : w.ρDM / 10 ^ 46 = 1 / 10 ^ 46 * w.ρDM := by ring
    rw [e, ENNReal.ofReal_mul (by positivity), ← hw, ← lintegral_indicator_const hSm]
    unfold evapRate
    apply lintegral_mono
    intro M
    by_cases hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)
    · rw [Set.indicator_of_mem hM]
      exact ENNReal.ofReal_le_ofReal (rate_lower hM)
    · simp [hM]
  · unfold evapRate
    have e : w.ρDM / 10 ^ 26 = 1 / 10 ^ 26 * w.ρDM := by ring
    rw [e, ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ M, ENNReal.ofReal (massLossRatePerGram M) ∂w.pbh
        ≤ ∫⁻ _M, ENNReal.ofReal ((1 : ℝ) / 10 ^ 26) ∂w.pbh := by
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          exact ENNReal.ofReal_le_ofReal (rate_upper hM)
      _ = ENNReal.ofReal ((1 : ℝ) / 10 ^ 26) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal ((1 : ℝ) / 10 ^ 26) * ENNReal.ofReal w.ρDM := by
          gcongr
          exact w.pbh_le_DM

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have h0 : evapRate emptyWorld = 0 := by
    unfold evapRate
    show (∫⁻ M, ENNReal.ofReal (massLossRatePerGram M) ∂(0 : Measure ℝ)) = 0
    simp
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  have hr : emptyWorld.ρDM = 1 := rfl
  rw [hr] at h1
  norm_num at h1
