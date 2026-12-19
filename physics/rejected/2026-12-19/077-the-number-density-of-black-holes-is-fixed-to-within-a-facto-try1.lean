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

/-- Number density (per cm^3) of primordial black holes: each BH of mass `M`
contributes `1/M` per unit of mass density. -/
def numberDensity (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- The number density of black holes lies between `ρDM / 1e23` and `ρDM / 1e17`. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
  numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17)

-- @@ Proof
open MeasureTheory

lemma window_full (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hsplit : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = w.pbh Set.univ :=
    measure_add_measure_compl measurableSet_Icc
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [h']; exact ENNReal.ofReal_ne_top
  have hle : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) + 0 := by
    rw [hsplit, add_zero, h']; exact w.pbh_le_DM
  exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hfin hle)

lemma window_ae (w : World) (h : Hypothesis w) :
    ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
  first
  | exact mem_ae_iff.mpr (window_full w h)
  | exact ae_iff.mpr (window_full w h)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hae := window_ae w h
  constructor
  · have e : w.ρDM / 10 ^ 23 = (1 / 10 ^ 23) * w.ρDM := by ring
    have hp : (0 : ℝ) ≤ 1 / 10 ^ 23 := by positivity
    rw [e, ENNReal.ofReal_mul hp, ← h']
    have hmono : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≤ w.pbh Set.univ :=
      measure_mono (Set.subset_univ _)
    calc ENNReal.ofReal (1 / 10 ^ 23) * w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
        ≤ ENNReal.ofReal (1 / 10 ^ 23) * w.pbh Set.univ := by
          first
          | exact mul_le_mul_of_nonneg_left hmono zero_le
          | exact mul_le_mul_left' hmono _
          | exact mul_le_mul_of_nonneg_left hmono (by positivity)
          | (gcongr)
      _ = ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 23) ∂w.pbh := (lintegral_const _).symm
      _ ≤ numberDensity w := by
          unfold numberDensity
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM.1
          exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hM0 hM.2)
  · have e : w.ρDM / 10 ^ 17 = (1 / 10 ^ 17) * w.ρDM := by ring
    have hp : (0 : ℝ) ≤ 1 / 10 ^ 17 := by positivity
    rw [e, ENNReal.ofReal_mul hp]
    have hDM := w.pbh_le_DM
    calc numberDensity w ≤ ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 17) ∂w.pbh := by
          unfold numberDensity
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          have h17 : (0 : ℝ) < 10 ^ 17 := by positivity
          exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le h17 hM.1)
      _ = ENNReal.ofReal (1 / 10 ^ 17) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (1 / 10 ^ 17) * ENNReal.ofReal w.ρDM := by
          first
          | exact mul_le_mul_of_nonneg_left hDM zero_le
          | exact mul_le_mul_left' hDM _
          | exact mul_le_mul_of_nonneg_left hDM (by positivity)
          | (gcongr)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  intro hR
  have h0 : numberDensity emptyWorld = 0 := by
    unfold numberDensity
    show ∫⁻ M, ENNReal.ofReal (1 / M) ∂(0 : Measure ℝ) = 0
    first
    | exact lintegral_zero_measure _
    | simp
  have h1 := hR.1
  rw [h0] at h1
  have hpos : (0 : ℝ) < emptyWorld.ρDM / 10 ^ 23 := by
    show (0 : ℝ) < 1 / 10 ^ 23
    positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne' (nonpos_iff_eq_zero.mp h1)
