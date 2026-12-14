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

/-- Fractional Hawking mass-loss rate (s^-1) of a black hole of mass `M` grams:
with dM/dt = -K/M^2 and lifetime M^3/(3K), one has |dM/dt|/M = 1/(3 lifetime). -/
def evapRate (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Hawking mass-loss rate density (g cm^-3 s^-1) of the whole PBH population. -/
def massLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (evapRate M) ∂w.pbh

/-- Dark matter evaporates: its Hawking mass-loss rate is pinned between the
rates set by the window edges, and in particular is strictly positive. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 23)) ≤ massLossRate w ∧
  massLossRate w ≤ ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 17))

-- @@ Proof
open MeasureTheory

lemma lifeK_pos : 0 < 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4) := by
  unfold GNewton hbar cLight; positivity

lemma lifetime_eq (M : ℝ) :
    lifetime M = 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4) * M ^ 3 := by
  unfold lifetime; ring

lemma lifetime_pos {M : ℝ} (h : 0 < M) : 0 < lifetime M := by
  rw [lifetime_eq]; exact mul_pos lifeK_pos (pow_pos h 3)

lemma lifetime_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  rw [lifetime_eq, lifetime_eq]
  have h3 : a ^ 3 ≤ b ^ 3 := by gcongr
  exact mul_le_mul_of_nonneg_left h3 lifeK_pos.le

lemma evapRate_pos {M : ℝ} (h : 0 < M) : 0 < evapRate M := by
  unfold evapRate
  exact one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 3) (lifetime_pos h))

lemma e17_pos : 0 < evapRate ((10 : ℝ) ^ 17) := evapRate_pos (by norm_num)

lemma e23_pos : 0 < evapRate ((10 : ℝ) ^ 23) := evapRate_pos (by norm_num)

lemma evap_bounds {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    evapRate ((10 : ℝ) ^ 23) ≤ evapRate M ∧ evapRate M ≤ evapRate ((10 : ℝ) ^ 17) := by
  have h17 : (0 : ℝ) < 10 ^ 17 := by norm_num
  have hMpos : 0 < M := lt_of_lt_of_le h17 hM.1
  have hL1 : lifetime ((10 : ℝ) ^ 17) ≤ lifetime M := lifetime_mono h17.le hM.1
  have hL2 : lifetime M ≤ lifetime ((10 : ℝ) ^ 23) := lifetime_mono hMpos.le hM.2
  have hp17 := lifetime_pos h17
  have hpM := lifetime_pos hMpos
  unfold evapRate
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hw]; exact ENNReal.ofReal_ne_top
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, hw]
    exact tsub_eq_zero_of_le w.pbh_le_DM
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]; exact hcompl
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
    apply le_antisymm w.pbh_le_DM
    rw [← hw]; exact measure_mono (Set.subset_univ _)
  unfold Result massLossRate
  constructor
  · calc ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 23))
          = ∫⁻ _, ENNReal.ofReal (evapRate ((10 : ℝ) ^ 23)) ∂w.pbh := by
            rw [lintegral_const, huniv, mul_comm w.ρDM (evapRate _),
              ENNReal.ofReal_mul e23_pos.le]
      _ ≤ ∫⁻ M, ENNReal.ofReal (evapRate M) ∂w.pbh :=
            lintegral_mono_ae (hae.mono fun M hM =>
              ENNReal.ofReal_le_ofReal (evap_bounds hM).1)
  · calc ∫⁻ M, ENNReal.ofReal (evapRate M) ∂w.pbh
          ≤ ∫⁻ _, ENNReal.ofReal (evapRate ((10 : ℝ) ^ 17)) ∂w.pbh :=
            lintegral_mono_ae (hae.mono fun M hM =>
              ENNReal.ofReal_le_ofReal (evap_bounds hM).2)
      _ = ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 17)) := by
            rw [lintegral_const, huniv, mul_comm w.ρDM (evapRate _),
              ENNReal.ofReal_mul e17_pos.le]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  intro h
  have h0 : massLossRate emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (evapRate M) ∂(0 : Measure ℝ) = 0
    simp
  have h2 : ENNReal.ofReal (emptyWorld.ρDM * evapRate ((10 : ℝ) ^ 23)) = 0 :=
    nonpos_iff_eq_zero.mp (h.1.trans h0.le)
  rw [ENNReal.ofReal_eq_zero] at h2
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [hρ] at h2
  linarith [e23_pos]
