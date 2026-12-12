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

/-- Hawking emission floor: the dark-matter mass radiated in one present cosmic
age (linearised: rate `M / (3 τ(M))` per hole, times `tUniverse`) is at least
`10^-27` of the total dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 27)
    ≤ ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh

-- @@ Proof
open MeasureTheory

lemma lifetime_pos {M : ℝ} (hM : 0 < M) : 0 < lifetime M := by
  unfold lifetime GNewton hbar cLight
  apply div_pos
  · apply mul_pos
    · positivity
    · exact pow_pos hM 3
  · positivity

lemma lifetime_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  have ha' : 0 ≤ a := ha.le
  unfold lifetime GNewton hbar cLight
  gcongr

lemma lifetime_top : 3 * lifetime ((10 : ℝ) ^ 23) ≤ (10 : ℝ) ^ 27 * tUniverse := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 := by
    unfold GNewton; positivity
  have key : 3 * (5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 * 4)
      ≤ (10 : ℝ) ^ 27 * tUniverse * (hbar * cLight ^ 4) := by
    unfold tUniverse hbar cLight GNewton; norm_num
  nlinarith [mul_le_mul_of_nonneg_left hπ hpos]

lemma bound_on_window {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    1 / (10 : ℝ) ^ 27 ≤ tUniverse / (3 * lifetime M) := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have hL : 0 < lifetime M := lifetime_pos hM0
  have hmono := lifetime_mono hM0 hM.2
  have htop := lifetime_top
  rw [div_le_div_iff₀ (by positivity) (mul_pos three_pos hL)]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  unfold Result
  calc ENNReal.ofReal (w.ρDM / 10 ^ 27)
      = ENNReal.ofReal (1 / 10 ^ 27)
          * w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := by
        rw [h, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ∫⁻ _M in Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23),
          ENNReal.ofReal (1 / 10 ^ 27) ∂w.pbh := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ M in Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23),
          ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh := by
        apply setLIntegral_mono' measurableSet_Icc
        intro M hM
        exact ENNReal.ofReal_le_ofReal (bound_on_window hM)
    _ ≤ ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh :=
        setLIntegral_le_lintegral _ _

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  unfold Result
  show ¬ (ENNReal.ofReal (1 / 10 ^ 27)
      ≤ ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂(0 : Measure ℝ))
  rw [lintegral_zero_measure, not_le, ENNReal.ofReal_pos]
  positivity
