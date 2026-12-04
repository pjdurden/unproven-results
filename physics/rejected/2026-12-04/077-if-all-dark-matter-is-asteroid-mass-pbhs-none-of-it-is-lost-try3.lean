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

/-- Dark matter still present a time `t` (s) from now: the non-PBH part (taken as
stable) plus the PBH mass held in holes whose remaining Hawking lifetime exceeds `t`. -/
def darkMatterLeft (w : World) (t : ℝ) : ENNReal :=
  (ENNReal.ofReal w.ρDM - w.pbh Set.univ) + w.pbh {M : ℝ | t < lifetime M}

/-- All dark matter survives for 1e25 s, and none of it survives 1e45 s. -/
def Result (w : World) : Prop :=
  darkMatterLeft w ((10 : ℝ) ^ 25) = ENNReal.ofReal w.ρDM ∧
  darkMatterLeft w ((10 : ℝ) ^ 45) = 0

-- @@ Proof
open MeasureTheory

lemma lifetime_lower {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) : (10 : ℝ) ^ 25 < lifetime M := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hA : 0 < 5120 * GNewton ^ 2 := by unfold GNewton; positivity
  have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ 17 := by positivity
  have hM0 : 0 ≤ M := le_trans h0 hM
  have h2 : (10 : ℝ) ^ 17 * (10 : ℝ) ^ 17 ≤ M * M := mul_le_mul hM hM h0 hM0
  have h3 : (10 : ℝ) ^ 17 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 17 ≤ M * M * M :=
    mul_le_mul h2 hM h0 (mul_nonneg hM0 hM0)
  have key : (10 : ℝ) ^ 25 * (hbar * cLight ^ 4)
      < 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 17) * 3 := by
    unfold hbar cLight GNewton; norm_num
  have h4 : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 17) * 3
      ≤ 5120 * GNewton ^ 2 * (M * M * M) * 3 := by
    have := mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  have hB : 0 ≤ 5120 * GNewton ^ 2 * (M * M * M) :=
    mul_nonneg hA.le (mul_nonneg (mul_nonneg hM0 hM0) hM0)
  have h5 : 5120 * GNewton ^ 2 * (M * M * M) * 3
      ≤ 5120 * GNewton ^ 2 * (M * M * M) * Real.pi :=
    mul_le_mul_of_nonneg_left hπ.le hB
  have e : 5120 * Real.pi * GNewton ^ 2 * M ^ 3
      = 5120 * GNewton ^ 2 * (M * M * M) * Real.pi := by ring
  unfold lifetime
  rw [lt_div_iff₀ hden, e]
  linarith

lemma lifetime_upper {M : ℝ} (h0 : 0 ≤ M) (hM : M ≤ (10 : ℝ) ^ 23) :
    lifetime M ≤ (10 : ℝ) ^ 45 := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hA : 0 < 5120 * GNewton ^ 2 := by unfold GNewton; positivity
  have hb : (0 : ℝ) ≤ (10 : ℝ) ^ 23 := by positivity
  have h2 : M * M ≤ (10 : ℝ) ^ 23 * (10 : ℝ) ^ 23 := mul_le_mul hM hM h0 hb
  have h3 : M * M * M ≤ (10 : ℝ) ^ 23 * (10 : ℝ) ^ 23 * (10 : ℝ) ^ 23 :=
    mul_le_mul h2 hM h0 (by positivity)
  have hB : 0 ≤ 5120 * GNewton ^ 2 * (M * M * M) :=
    mul_nonneg hA.le (mul_nonneg (mul_nonneg h0 h0) h0)
  have h5 : 5120 * GNewton ^ 2 * (M * M * M) * Real.pi
      ≤ 5120 * GNewton ^ 2 * (M * M * M) * 4 :=
    mul_le_mul_of_nonneg_left hπ hB
  have h4 : 5120 * GNewton ^ 2 * (M * M * M) * 4
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23 * (10 : ℝ) ^ 23 * (10 : ℝ) ^ 23) * 4 := by
    have := mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  have key : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23 * (10 : ℝ) ^ 23 * (10 : ℝ) ^ 23) * 4
      ≤ (10 : ℝ) ^ 45 * (hbar * cLight ^ 4) := by
    unfold hbar cLight GNewton; norm_num
  have e : 5120 * Real.pi * GNewton ^ 2 * M ^ 3
      = 5120 * GNewton ^ 2 * (M * M * M) * Real.pi := by ring
  unfold lifetime
  rw [div_le_iff₀ hden, e]
  linarith

lemma lifetime15_le : lifetime ((10 : ℝ) ^ 15) ≤ (10 : ℝ) ^ 25 := by
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left Real.pi_le_four hpos
  have key : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3 * 4
      ≤ (10 : ℝ) ^ 25 * (hbar * cLight ^ 4) := by
    unfold hbar cLight GNewton; norm_num
  have e : 5120 * Real.pi * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3
      = 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3 * Real.pi := by ring
  unfold lifetime
  rw [div_le_iff₀ hden, e]
  linarith

lemma lifetime15_ge : tUniverse ≤ lifetime ((10 : ℝ) ^ 15) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 15) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

/-- All dark matter in PBHs of mass 1e15 g: they survive today but are light. -/
def lightWorld : World where
  ρDM := 1
  ρDM_pos := one_pos
  pbh := Measure.dirac ((10 : ℝ) ^ 15)
  pbh_le_DM := by simp
  pbh_pos_mass := by
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_Iic.mp h) (by norm_num)
  pbh_survive := by
    have hsub : {M : ℝ | 0 < M ∧ lifetime M < tUniverse} ⊆ ({(10 : ℝ) ^ 15}ᶜ) := by
      intro M hM hEq
      rw [Set.mem_singleton_iff] at hEq
      rw [hEq] at hM
      exact absurd hM.2 (not_lt.mpr lifetime15_ge)
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro h
    exact absurd (Set.mem_singleton _) h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hS : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
    apply le_antisymm w.pbh_le_DM
    rw [← h']
    exact measure_mono (Set.subset_univ _)
  have hrest : ENNReal.ofReal w.ρDM - w.pbh Set.univ = 0 := by
    rw [huniv, tsub_self]
  constructor
  · unfold darkMatterLeft
    rw [hrest, zero_add]
    apply le_antisymm
    · rw [← huniv]
      exact measure_mono (Set.subset_univ _)
    · rw [← h']
      apply measure_mono
      intro M hM
      exact lifetime_lower hM.1
  · unfold darkMatterLeft
    rw [hrest, zero_add]
    refine measure_mono_null
      (?_ : {M : ℝ | (10 : ℝ) ^ 45 < lifetime M}
        ⊆ (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ) ?_
    · intro M hM hMI
      exact absurd hM
        (not_lt.mpr (lifetime_upper (le_trans (by positivity) hMI.1) hMI.2))
    · rw [measure_compl hS (by rw [h']; exact ENNReal.ofReal_ne_top), huniv, h', tsub_self]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lightWorld, ?_⟩
  intro h
  have h1 := h.1
  have hz : Measure.dirac ((10 : ℝ) ^ 15) {M : ℝ | (10 : ℝ) ^ 25 < lifetime M} = 0 := by
    rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
    intro hm
    exact absurd hm (not_lt.mpr lifetime15_le)
  change ENNReal.ofReal 1 - Measure.dirac ((10 : ℝ) ^ 15) Set.univ
      + Measure.dirac ((10 : ℝ) ^ 15) {M : ℝ | (10 : ℝ) ^ 25 < lifetime M}
      = ENNReal.ofReal 1 at h1
  rw [measure_univ, hz] at h1
  simp at h1
