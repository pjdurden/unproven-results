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

/-- Hawking power per gram of black hole (erg s^-1 g^-1) for a hole of mass `M`
grams: c^2 |dM/dt| / M with |dM/dt| = ħ c^4 / (15360 π G^2 M^2), the rate whose
integral gives `lifetime`. -/
def specificPower (M : ℝ) : ℝ :=
  hbar * cLight ^ 6 / (15360 * Real.pi * GNewton ^ 2 * M ^ 3)

/-- Hawking luminosity density (erg s^-1 cm^-3) of the PBH population. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * (2 / 10 ^ 24)) ≤ hawkingPower w ∧
  hawkingPower w ≤ ENNReal.ofReal (w.ρDM * (4 / 10 ^ 6))

-- @@ Proof
open MeasureTheory

lemma den_pos {M : ℝ} (hM : 0 < M) :
    0 < 15360 * Real.pi * GNewton ^ 2 * M ^ 3 := by
  have hG : 0 < GNewton ^ 2 := by unfold GNewton; positivity
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hG) (pow_pos hM 3)

lemma sp_lower {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    2 / 10 ^ 24 ≤ specificPower M := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  unfold specificPower
  rw [le_div_iff₀ (den_pos hM0)]
  have hM3 : M ^ 3 ≤ ((10 : ℝ) ^ 23) ^ 3 := pow_le_pow_left₀ hM0.le hM.2 3
  have h1 : Real.pi * M ^ 3 ≤ 4 * ((10 : ℝ) ^ 23) ^ 3 :=
    mul_le_mul Real.pi_le_four hM3 (pow_nonneg hM0.le 3) (by norm_num)
  have hc : 0 ≤ 2 / 10 ^ 24 * 15360 * GNewton ^ 2 := by unfold GNewton; positivity
  have h2 : (2 / 10 ^ 24 * 15360 * GNewton ^ 2) * (4 * ((10 : ℝ) ^ 23) ^ 3)
      ≤ hbar * cLight ^ 6 := by
    unfold GNewton hbar cLight; norm_num
  calc 2 / 10 ^ 24 * (15360 * Real.pi * GNewton ^ 2 * M ^ 3)
      = (2 / 10 ^ 24 * 15360 * GNewton ^ 2) * (Real.pi * M ^ 3) := by ring
    _ ≤ (2 / 10 ^ 24 * 15360 * GNewton ^ 2) * (4 * ((10 : ℝ) ^ 23) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ ≤ hbar * cLight ^ 6 := h2

lemma sp_upper {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    specificPower M ≤ 4 / 10 ^ 6 := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  unfold specificPower
  rw [div_le_iff₀ (den_pos hM0)]
  have hM3 : ((10 : ℝ) ^ 17) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM.1 3
  have h1 : 3 * ((10 : ℝ) ^ 17) ^ 3 ≤ Real.pi * M ^ 3 :=
    mul_le_mul Real.pi_gt_three.le hM3 (by positivity) Real.pi_pos.le
  have hc : 0 ≤ 4 / 10 ^ 6 * 15360 * GNewton ^ 2 := by unfold GNewton; positivity
  have h2 : hbar * cLight ^ 6
      ≤ (4 / 10 ^ 6 * 15360 * GNewton ^ 2) * (3 * ((10 : ℝ) ^ 17) ^ 3) := by
    unfold GNewton hbar cLight; norm_num
  calc hbar * cLight ^ 6
      ≤ (4 / 10 ^ 6 * 15360 * GNewton ^ 2) * (3 * ((10 : ℝ) ^ 17) ^ 3) := h2
    _ ≤ (4 / 10 ^ 6 * 15360 * GNewton ^ 2) * (Real.pi * M ^ 3) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = 4 / 10 ^ 6 * (15360 * Real.pi * GNewton ^ 2 * M ^ 3) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hS : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM :=
    le_antisymm w.pbh_le_DM (by rw [← h]; exact measure_mono (Set.subset_univ _))
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    have hsplit := measure_add_measure_compl (μ := w.pbh) hS
    have hle : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
          + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
        ≤ w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) + 0 := by
      rw [add_zero, hsplit, huniv, h]
    exact le_antisymm
      (ENNReal.le_of_add_le_add_left (by rw [h]; exact ENNReal.ofReal_ne_top) hle)
      (by positivity)
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    mem_ae_iff.mpr hcompl
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (w.ρDM * (2 / 10 ^ 24))
        = ∫⁻ _M, ENNReal.ofReal (2 / 10 ^ 24) ∂w.pbh := by
          rw [lintegral_const, huniv, mul_comm w.ρDM, ENNReal.ofReal_mul (by norm_num)]
      _ ≤ hawkingPower w :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (sp_lower hM))
  · calc hawkingPower w
        ≤ ∫⁻ _M, ENNReal.ofReal (4 / 10 ^ 6) ∂w.pbh :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (sp_upper hM))
      _ = ENNReal.ofReal (w.ρDM * (4 / 10 ^ 6)) := by
          rw [lintegral_const, huniv, mul_comm w.ρDM, ENNReal.ofReal_mul (by norm_num)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  intro hR
  have h1 := hR.1
  have h0 : hawkingPower emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (specificPower M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  rw [h0] at h1
  have hpos : (0 : ℝ) < emptyWorld.ρDM * (2 / 10 ^ 24) := by
    show (0 : ℝ) < 1 * (2 / 10 ^ 24)
    norm_num
  exact (ENNReal.ofReal_pos.mpr hpos).ne' (le_antisymm h1 (by positivity))
