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

/-- Fraction of the cosmological dark-matter density radiated away by Hawking
emission over one present age of the universe. A hole of lifetime `τ ∝ M^3` loses
mass at rate `M / (3 τ)`, so the radiated mass density per second is
`∫ 1 / (3 τ(M)) dρ_PBH(M)`. Result: this depletion is below one part in 10^8. -/
def Result (w : World) : Prop :=
  ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh
    ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)

-- @@ Proof
open MeasureTheory

lemma tU_pos : 0 < tUniverse := by unfold tUniverse; positivity

lemma lifetime_mono {m M : ℝ} (hm : 0 < m) (h : m ≤ M) : lifetime m ≤ lifetime M := by
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hc : 0 ≤ 5120 * Real.pi * GNewton ^ 2 := by unfold GNewton; positivity
  have h1 : m * m ≤ M * M := mul_le_mul h h hm.le (hm.le.trans h)
  have h2 : m * m * m ≤ M * M * M := mul_le_mul h1 h hm.le (mul_self_nonneg M)
  have h3 : m ^ 3 ≤ M ^ 3 := by
    calc m ^ 3 = m * m * m := by ring
      _ ≤ M * M * M := h2
      _ = M ^ 3 := by ring
  unfold lifetime
  rw [div_le_div_iff₀ hden hden]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc) hden.le

lemma lifetime17 : 100000000 * tUniverse ≤ 3 * lifetime ((10 : ℝ) ^ 17) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hL : 100000000 * tUniverse / 3 ≤ lifetime ((10 : ℝ) ^ 17) := by
    unfold lifetime
    rw [le_div_iff₀ hden]
    have key : 100000000 * tUniverse / 3 * (hbar * cLight ^ 4)
        ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 := by
      unfold tUniverse hbar cLight GNewton; norm_num
    have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 := by
      unfold GNewton; positivity
    have h2 := mul_le_mul_of_nonneg_left hπ hpos
    nlinarith [key, h2]
  have h3 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 3 by norm_num)
  calc (100000000 : ℝ) * tUniverse = 3 * (100000000 * tUniverse / 3) := by ring
    _ ≤ 3 * lifetime ((10 : ℝ) ^ 17) := h3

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

lemma lifetime16_le : 3 * lifetime ((10 : ℝ) ^ 16) ≤ 100000000 * tUniverse / 2 := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hL : lifetime ((10 : ℝ) ^ 16) ≤ 100000000 * tUniverse / 6 := by
    unfold lifetime
    rw [div_le_iff₀ hden]
    have key : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 16) ^ 3 * 4
        ≤ 100000000 * tUniverse / 6 * (hbar * cLight ^ 4) := by
      unfold tUniverse hbar cLight GNewton; norm_num
    have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 16) ^ 3 := by
      unfold GNewton; positivity
    have h2 := mul_le_mul_of_nonneg_left hπ hpos
    nlinarith [key, h2]
  linarith

lemma rate_le (M : ℝ) (hM : (10 : ℝ) ^ 17 ≤ M) :
    tUniverse / (3 * lifetime M) ≤ 1 / 100000000 := by
  have h17 := lifetime17
  have htU := tU_pos
  have hτ0 : 0 < 3 * lifetime ((10 : ℝ) ^ 17) := by linarith
  have hmono := lifetime_mono (by norm_num : (0 : ℝ) < 10 ^ 17) hM
  have hτM : 0 < 3 * lifetime M := by linarith
  calc tUniverse / (3 * lifetime M)
      ≤ tUniverse / (3 * lifetime ((10 : ℝ) ^ 17)) := by
        rw [div_le_div_iff₀ hτM hτ0]
        exact mul_le_mul_of_nonneg_left (by linarith) htU.le
    _ ≤ 1 / 100000000 := by
        rw [div_le_div_iff₀ hτ0 (by norm_num)]
        linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Result
  have hS : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hH]; exact ENNReal.ofReal_ne_top
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    have hle : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
          + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
        ≤ w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) + 0 := by
      rw [add_zero, measure_add_measure_compl hS, hH]
      exact w.pbh_le_DM
    exact le_zero_iff.mp (ENNReal.le_of_add_le_add_left hfin hle)
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    mem_ae_iff.mpr hcompl
  have hDM := w.pbh_le_DM
  calc ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh
      ≤ ∫⁻ _M, ENNReal.ofReal (1 / 100000000) ∂w.pbh :=
        lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (rate_le M hM.1))
    _ = ENNReal.ofReal (1 / 100000000) * w.pbh Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (1 / 100000000) * ENNReal.ofReal w.ρDM := by gcongr
    _ = ENNReal.ofReal (w.ρDM / 10 ^ 8) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 100000000)]
        congr 1
        ring

/-- All dark matter in PBHs of mass 1e16 g: allowed by evaporation, outside the window. -/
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

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lightWorld, ?_⟩
  intro h
  have h' : ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M))
      ∂(Measure.dirac ((10 : ℝ) ^ 16)) ≤ ENNReal.ofReal (1 / 10 ^ 8) := h
  rw [lintegral_dirac] at h'
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)).mp h'
  have e : (1 : ℝ) / 10 ^ 8 = 1 / 100000000 := by norm_num
  rw [e] at h2
  have hge := lifetime_ge16
  have hle := lifetime16_le
  have htU := tU_pos
  have hτ : 0 < 3 * lifetime ((10 : ℝ) ^ 16) := by linarith
  have hlt : 1 / 100000000 < tUniverse / (3 * lifetime ((10 : ℝ) ^ 16)) := by
    rw [lt_div_iff₀ hτ]
    calc (1 : ℝ) / 100000000 * (3 * lifetime ((10 : ℝ) ^ 16))
        ≤ 1 / 100000000 * (100000000 * tUniverse / 2) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = tUniverse / 2 := by ring
      _ < tUniverse := by linarith
  exact absurd h2 (not_le.mpr hlt)
