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

/-- Hawking power per gram (erg s^-1 g^-1) emitted by black holes of mass `M`:
P(M)/M = c^2 / (3 τ(M)). -/
def hawkingRate (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Total Hawking power per unit volume emitted by the PBH population. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingRate M) ∂w.pbh

/-- The dark matter's Hawking emissivity lies between the per-gram rates at
1e23 g and at 1e17 g, multiplied by the dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 23)) ≤ hawkingEmissivity w ∧
  hawkingEmissivity w ≤ ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 17))

-- @@ Proof
open MeasureTheory

lemma lifetime_eq (M : ℝ) :
    lifetime M = (5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4)) * M ^ 3 := by
  unfold lifetime
  ring

lemma K_pos : 0 < 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4) := by
  unfold GNewton hbar cLight
  positivity

lemma lifetime_pos {x : ℝ} (hx : 0 < x) : 0 < lifetime x := by
  rw [lifetime_eq]
  exact mul_pos K_pos (pow_pos hx 3)

lemma lifetime_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : lifetime x ≤ lifetime y := by
  rw [lifetime_eq, lifetime_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 3) K_pos.le

lemma rate_upper {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    hawkingRate M ≤ hawkingRate ((10 : ℝ) ^ 17) := by
  have h0 : (0 : ℝ) < (10 : ℝ) ^ 17 := by norm_num
  have ha := lifetime_pos h0
  have hM0 : 0 < M := lt_of_lt_of_le h0 hM.1
  have hb := lifetime_pos hM0
  have hle := lifetime_mono h0.le hM.1
  have hc : 0 ≤ cLight ^ 2 := sq_nonneg _
  unfold hawkingRate
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

lemma rate_lower {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    hawkingRate ((10 : ℝ) ^ 23) ≤ hawkingRate M := by
  have h0 : (0 : ℝ) < (10 : ℝ) ^ 17 := by norm_num
  have hM0 : 0 < M := lt_of_lt_of_le h0 hM.1
  have ha := lifetime_pos hM0
  have hle := lifetime_mono hM0.le hM.2
  have hc : 0 ≤ cLight ^ 2 := sq_nonneg _
  unfold hawkingRate
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    have h1 : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
        + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = w.pbh Set.univ :=
      measure_add_measure_compl measurableSet_Icc
    have h2 : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
        ≤ ENNReal.ofReal w.ρDM + 0 := by
      calc ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
          = w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
            + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ := by rw [h']
        _ = w.pbh Set.univ := h1
        _ ≤ ENNReal.ofReal w.ρDM := w.pbh_le_DM
        _ = ENNReal.ofReal w.ρDM + 0 := (add_zero _).symm
    exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h2)
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]
    exact hc
  unfold Result hawkingEmissivity
  constructor
  · calc ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 23))
        = ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 23)) * ENNReal.ofReal w.ρDM := by
          rw [ENNReal.ofReal_mul w.ρDM_pos.le]; ring
      _ = ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 23))
          * w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := by rw [h']
      _ ≤ ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 23)) * w.pbh Set.univ :=
          mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
      _ = ∫⁻ _, ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 23)) ∂w.pbh :=
          (lintegral_const _).symm
      _ ≤ ∫⁻ M, ENNReal.ofReal (hawkingRate M) ∂w.pbh :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (rate_lower hM))
  · calc ∫⁻ M, ENNReal.ofReal (hawkingRate M) ∂w.pbh
        ≤ ∫⁻ _, ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 17)) ∂w.pbh :=
          lintegral_mono_ae (hae.mono fun M hM => ENNReal.ofReal_le_ofReal (rate_upper hM))
      _ = ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 17)) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (hawkingRate ((10 : ℝ) ^ 17)) * ENNReal.ofReal w.ρDM :=
          mul_le_mul_of_nonneg_left w.pbh_le_DM zero_le
      _ = ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 17)) := by
          rw [ENNReal.ofReal_mul w.ρDM_pos.le]; ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have h1 := h.1
  unfold hawkingEmissivity at h1
  have hpos : 0 < hawkingRate ((10 : ℝ) ^ 23) := by
    have hl := lifetime_pos (show (0 : ℝ) < (10 : ℝ) ^ 23 by norm_num)
    unfold hawkingRate
    exact div_pos (by unfold cLight; positivity) (by linarith)
  have hz : emptyWorld.pbh = 0 := rfl
  rw [hz, lintegral_zero_measure] at h1
  have hp : 0 < ENNReal.ofReal (emptyWorld.ρDM * hawkingRate ((10 : ℝ) ^ 23)) :=
    ENNReal.ofReal_pos.mpr (mul_pos emptyWorld.ρDM_pos hpos)
  exact absurd h1 (not_le.mpr hp)
