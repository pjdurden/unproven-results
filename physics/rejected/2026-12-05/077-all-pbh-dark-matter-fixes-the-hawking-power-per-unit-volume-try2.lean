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

/-- Mass-independent coefficient of the Hawking lifetime law, `lifetime M = K M^3`. -/
def lifetimeCoeff : ℝ := 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4)

/-- Hawking power per gram of a black hole of mass `M` (erg g^-1 s^-1):
with `τ = K M^3`, `dM/dt = -M/(3τ)`, so the luminosity per unit mass is `c^2/(3τ)`. -/
def hawkingPowerPerGram (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Total Hawking power per unit volume (erg cm^-3 s^-1) of the PBH population. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPowerPerGram M) ∂w.pbh

/-- The dark matter's Hawking power density is pinned between the values set by
10^23 g and 10^17 g black holes. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 23)) ≤ hawkingPower w ∧
  hawkingPower w ≤ ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 17))

-- @@ Proof
open MeasureTheory

lemma lifetimeCoeff_pos : 0 < lifetimeCoeff := by
  unfold lifetimeCoeff GNewton hbar cLight
  have := Real.pi_pos
  positivity

lemma cLight_pos : 0 < cLight := by
  unfold cLight; positivity

lemma lifetime_eq (M : ℝ) : lifetime M = lifetimeCoeff * M ^ 3 := by
  unfold lifetime lifetimeCoeff
  ring

lemma lifetime_pos {a : ℝ} (ha : 0 < a) : 0 < lifetime a := by
  rw [lifetime_eq a]
  exact mul_pos lifetimeCoeff_pos (pow_pos ha 3)

lemma lifetime_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  rw [lifetime_eq a, lifetime_eq b]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h3 : a ^ 3 ≤ b ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab)
      (add_nonneg (add_nonneg (sq_nonneg a) (mul_nonneg ha.le hb.le)) (sq_nonneg b))]
  exact mul_le_mul_of_nonneg_left h3 lifetimeCoeff_pos.le

lemma power_pos {a : ℝ} (ha : 0 < a) : 0 < hawkingPowerPerGram a := by
  unfold hawkingPowerPerGram
  have h := lifetime_pos ha
  exact div_pos (pow_pos cLight_pos 2) (by linarith)

lemma power_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    hawkingPowerPerGram b ≤ hawkingPowerPerGram a := by
  unfold hawkingPowerPerGram
  have h1 : 0 < 3 * lifetime a := by have := lifetime_pos ha; linarith
  have h2 : 3 * lifetime a ≤ 3 * lifetime b := by have := lifetime_mono ha hab; linarith
  rw [div_eq_mul_one_div (cLight ^ 2) (3 * lifetime b),
    div_eq_mul_one_div (cLight ^ 2) (3 * lifetime a)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h1 h2) (sq_nonneg _)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hIcc : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hH]; exact ENNReal.ofReal_ne_top
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
    apply le_antisymm w.pbh_le_DM
    rw [← hH]
    exact measure_mono (Set.subset_univ _)
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl hIcc hfin, huniv, hH]
    simp
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]
    exact hcompl
  constructor
  · calc ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 23))
        = ENNReal.ofReal (hawkingPowerPerGram ((10 : ℝ) ^ 23)) * w.pbh Set.univ := by
          rw [huniv, ENNReal.ofReal_mul w.ρDM_pos.le]
          exact mul_comm _ _
      _ = ∫⁻ _M, ENNReal.ofReal (hawkingPowerPerGram ((10 : ℝ) ^ 23)) ∂w.pbh :=
          (lintegral_const _).symm
      _ ≤ hawkingPower w := by
          unfold hawkingPower
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          apply ENNReal.ofReal_le_ofReal
          exact power_anti (lt_of_lt_of_le (by positivity) hM.1) hM.2
  · calc hawkingPower w
        ≤ ∫⁻ _M, ENNReal.ofReal (hawkingPowerPerGram ((10 : ℝ) ^ 17)) ∂w.pbh := by
          unfold hawkingPower
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          apply ENNReal.ofReal_le_ofReal
          exact power_anti (by positivity) hM.1
      _ = ENNReal.ofReal (hawkingPowerPerGram ((10 : ℝ) ^ 17)) * w.pbh Set.univ :=
          lintegral_const _
      _ = ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 17)) := by
          rw [huniv, ENNReal.ofReal_mul w.ρDM_pos.le]
          exact mul_comm _ _

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  intro h
  have h1 := h.1
  have hz : hawkingPower emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (hawkingPowerPerGram M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  rw [hz] at h1
  have hp : 0 < emptyWorld.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 23) :=
    mul_pos emptyWorld.ρDM_pos (power_pos (by positivity))
  exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hp))
