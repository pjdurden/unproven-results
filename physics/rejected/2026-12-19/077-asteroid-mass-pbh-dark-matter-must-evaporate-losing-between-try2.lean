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

/-- Dark-matter mass density (g cm^-3) radiated by Hawking evaporation over one
present age of the universe, at the present rate: a hole of mass `M` loses mass at
rate `M / (3 * lifetime M)`, and there are `dρ / M` such holes. -/
def hawkingLoss (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh

/-- Dark matter evaporates: per age of the universe it loses at least a fraction
1e-27 of its density and at most a fraction 1e-8. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 27) ≤ hawkingLoss w ∧
  hawkingLoss w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)

-- @@ Proof
open MeasureTheory

def hawkingK : ℝ := 5120 * GNewton ^ 2 / (hbar * cLight ^ 4)

lemma hawkingK_pos : 0 < hawkingK := by
  unfold hawkingK GNewton hbar cLight; positivity

lemma lifetime_eq (M : ℝ) : lifetime M = Real.pi * (hawkingK * M ^ 3) := by
  unfold lifetime hawkingK; ring

lemma lifetime_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    lifetime x ≤ lifetime y := by
  rw [lifetime_eq x, lifetime_eq y]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 3) hawkingK_pos.le)
    Real.pi_pos.le

lemma lifetime_bounds (M : ℝ) (hM : 0 ≤ M) :
    3 * (hawkingK * M ^ 3) ≤ lifetime M ∧ lifetime M ≤ 4 * (hawkingK * M ^ 3) := by
  have hB : 0 ≤ hawkingK * M ^ 3 := mul_nonneg hawkingK_pos.le (pow_nonneg hM 3)
  rw [lifetime_eq]
  exact ⟨mul_le_mul_of_nonneg_right Real.pi_gt_three.le hB,
    mul_le_mul_of_nonneg_right Real.pi_le_four hB⟩

lemma num_upper :
    10 ^ 8 * tUniverse ≤ 3 * (3 * (hawkingK * ((10 : ℝ) ^ 17) ^ 3)) := by
  unfold tUniverse hawkingK GNewton hbar cLight; norm_num

lemma num_lower :
    3 * (4 * (hawkingK * ((10 : ℝ) ^ 23) ^ 3)) ≤ 10 ^ 27 * tUniverse := by
  unfold tUniverse hawkingK GNewton hbar cLight; norm_num

lemma tU_pos : 0 < tUniverse := by unfold tUniverse; positivity

lemma three_lifetime_pos (M : ℝ) (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    10 ^ 8 * tUniverse ≤ 3 * lifetime M ∧ 0 < 3 * lifetime M := by
  have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ 17 := by positivity
  have hmono := lifetime_mono h0 hM.1
  have hb := (lifetime_bounds ((10 : ℝ) ^ 17) h0).1
  have hn := num_upper
  have ht := tU_pos
  constructor
  · linarith
  · nlinarith

lemma frac_upper (M : ℝ) (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    tUniverse / (3 * lifetime M) ≤ 1 / 10 ^ 8 := by
  obtain ⟨hchain, hL⟩ := three_lifetime_pos M hM
  rw [div_le_iff₀ hL]
  calc tUniverse = 1 / 10 ^ 8 * (10 ^ 8 * tUniverse) := by ring
    _ ≤ 1 / 10 ^ 8 * (3 * lifetime M) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)

lemma frac_lower (M : ℝ) (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    1 / 10 ^ 27 ≤ tUniverse / (3 * lifetime M) := by
  obtain ⟨_, hL⟩ := three_lifetime_pos M hM
  have h0 : (0 : ℝ) ≤ M := le_trans (by positivity) hM.1
  have hmono := lifetime_mono h0 hM.2
  have hb := (lifetime_bounds ((10 : ℝ) ^ 23) (by positivity)).2
  have hn := num_lower
  have hchain : 3 * lifetime M ≤ 10 ^ 27 * tUniverse := by linarith
  rw [le_div_iff₀ hL]
  calc 1 / 10 ^ 27 * (3 * lifetime M) ≤ 1 / 10 ^ 27 * (10 ^ 27 * tUniverse) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = tUniverse := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  have huniv : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
    refine le_antisymm w.pbh_le_DM ?_
    rw [← h]
    exact measure_mono (Set.subset_univ _)
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [h]; exact ENNReal.ofReal_ne_top
  have hcompl : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, huniv, h, tsub_self]
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    ae_iff.2 hcompl
  constructor
  · calc ENNReal.ofReal (w.ρDM / 10 ^ 27)
          = ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 27) ∂w.pbh := by
            rw [lintegral_const, huniv,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 27)]
            congr 1; ring
      _ ≤ hawkingLoss w := by
            unfold hawkingLoss
            apply lintegral_mono_ae
            filter_upwards [hae] with M hM
            exact ENNReal.ofReal_le_ofReal (frac_lower M hM)
  · calc hawkingLoss w ≤ ∫⁻ _M, ENNReal.ofReal (1 / 10 ^ 8) ∂w.pbh := by
            unfold hawkingLoss
            apply lintegral_mono_ae
            filter_upwards [hae] with M hM
            exact ENNReal.ofReal_le_ofReal (frac_upper M hM)
      _ = ENNReal.ofReal (w.ρDM / 10 ^ 8) := by
            rw [lintegral_const, huniv,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)]
            congr 1; ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have h1 := h.1
  have hz : hawkingLoss emptyWorld = 0 := by
    unfold hawkingLoss
    exact lintegral_zero_measure _
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [hz, hρ] at h1
  exact absurd (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 10 ^ 27))
    (not_lt.mpr h1)
