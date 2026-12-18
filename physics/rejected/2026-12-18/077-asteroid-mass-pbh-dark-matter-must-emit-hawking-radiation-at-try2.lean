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

/-- Hawking luminosity per gram of a black hole of mass `M`, erg g^-1 s^-1:
`L(M)/M = c^2 / (3 τ(M))`. -/
def specificPower (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Hawking power radiated per unit volume by the PBH population. -/
def emissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

/-- The dark matter glows: its Hawking emissivity is bounded below and above by
the dark-matter density times the specific powers at 1e23 g and 1e17 g. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (specificPower ((10 : ℝ) ^ 23)) * ENNReal.ofReal w.ρDM ≤ emissivity w ∧
  emissivity w ≤ ENNReal.ofReal (specificPower ((10 : ℝ) ^ 17)) * ENNReal.ofReal w.ρDM

-- @@ Proof
open MeasureTheory

lemma lifetime_eq (M : ℝ) :
    lifetime M = 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4) * M ^ 3 := by
  unfold lifetime; ring

lemma lifetime_K_pos : 0 < 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4) := by
  unfold GNewton hbar cLight; positivity

lemma lifetime_pos {M : ℝ} (h : 0 < M) : 0 < lifetime M := by
  rw [lifetime_eq]; exact mul_pos lifetime_K_pos (pow_pos h 3)

lemma lifetime_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  have h3 : a ^ 3 ≤ b ^ 3 := by gcongr
  rw [lifetime_eq a, lifetime_eq b]
  exact mul_le_mul_of_nonneg_left h3 lifetime_K_pos.le

lemma sp_pos {M : ℝ} (h : 0 < M) : 0 < specificPower M := by
  have hl := lifetime_pos h
  unfold specificPower
  exact div_pos (by unfold cLight; positivity) (by linarith)

lemma sp_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : specificPower b ≤ specificPower a := by
  have h1 := lifetime_pos ha
  have h2 : lifetime a ≤ lifetime b := lifetime_mono ha.le hab
  have hb : 0 < 3 * lifetime b := by linarith
  have ha' : 0 < 3 * lifetime a := by linarith
  have hc : 0 ≤ cLight ^ 2 := sq_nonneg _
  unfold specificPower
  rw [le_div_iff₀ ha', div_mul_eq_mul_div, div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  have hU : w.pbh Set.univ = ENNReal.ofReal w.ρDM :=
    le_antisymm w.pbh_le_DM (by rw [← h]; exact measure_mono (Set.subset_univ _))
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (by rw [h]; exact ENNReal.ofReal_ne_top), hU, h,
      tsub_self]
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]; exact hc
  constructor
  · calc ENNReal.ofReal (specificPower ((10 : ℝ) ^ 23)) * ENNReal.ofReal w.ρDM
        = ∫⁻ _M, ENNReal.ofReal (specificPower ((10 : ℝ) ^ 23)) ∂w.pbh := by
          rw [lintegral_const, hU]
      _ ≤ ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh := by
          refine lintegral_mono_ae (hae.mono fun M hM => ?_)
          have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) hM.1
          exact ENNReal.ofReal_le_ofReal (sp_anti hM0 hM.2)
  · calc emissivity w
        = ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh := rfl
      _ ≤ ∫⁻ _M, ENNReal.ofReal (specificPower ((10 : ℝ) ^ 17)) ∂w.pbh := by
          refine lintegral_mono_ae (hae.mono fun M hM => ?_)
          exact ENNReal.ofReal_le_ofReal (sp_anti (by norm_num) hM.1)
      _ = ENNReal.ofReal (specificPower ((10 : ℝ) ^ 17)) * ENNReal.ofReal w.ρDM := by
          rw [lintegral_const, hU]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have h0 : emissivity emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (specificPower M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  have hp : 0 < specificPower ((10 : ℝ) ^ 23) := sp_pos (by norm_num)
  have h1 := h.1
  rw [h0] at h1
  have hne : ENNReal.ofReal (specificPower ((10 : ℝ) ^ 23))
      * ENNReal.ofReal emptyWorld.ρDM ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.ofReal_pos.mpr emptyWorld.ρDM_pos).ne'
  exact hne (nonpos_iff_eq_zero.mp h1)
