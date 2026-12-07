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

/-- Hawking power density of the black-hole population (erg cm^-3 s^-1): a hole of
mass `M` loses mass at rate `M / (3 * lifetime M)` (since lifetime scales as `M^3`);
weighting by the number distribution `pbh / M` and multiplying by `c^2` gives this. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh

/-- The dark matter radiates at least `ρDM * c^2 / (3 * lifetime 1e23)`, and no dark
matter is in holes that evaporate within 1e8 ages of the universe. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23)))) ≤ hawkingPower w ∧
  w.pbh {M : ℝ | 0 < M ∧ lifetime M < 10 ^ 8 * tUniverse} = 0

-- @@ Proof
open MeasureTheory

lemma lifetime_pos' (M : ℝ) (hM : 0 < M) : 0 < lifetime M := by
  unfold lifetime
  apply div_pos
  · exact mul_pos (by unfold GNewton; positivity) (pow_pos hM 3)
  · unfold hbar cLight; positivity

lemma lifetime_mono' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  unfold lifetime
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  have hnum : 0 ≤ 5120 * Real.pi * GNewton ^ 2 := by unfold GNewton; positivity
  rw [div_le_div_iff_of_pos_right hden]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 3) hnum

lemma long_life : 10 ^ 8 * tUniverse ≤ lifetime ((10 : ℝ) ^ 17) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : 10 ^ 8 * tUniverse * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

lemma compl_null (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  unfold Hypothesis at h
  have hI : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  have hsum := measure_add_measure_compl (μ := w.pbh) hI
  rw [h] at hsum
  have h2 : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ ENNReal.ofReal w.ρDM + 0 := by
    rw [add_zero, hsum]; exact w.pbh_le_DM
  have h3 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h2
  exact nonpos_iff_eq_zero.mp h3

lemma bound_le (M : ℝ) (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23)) ≤ cLight ^ 2 / (3 * lifetime M) := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have hτ := lifetime_pos' M hM0
  have hle := lifetime_mono' hM0.le hM.2
  have hτ23 := lifetime_pos' ((10 : ℝ) ^ 23) (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hnull := compl_null w h
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hI : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := measurableSet_Icc
  refine ⟨?_, ?_⟩
  · have hU : w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
      rw [← measure_add_measure_compl (μ := w.pbh) hI, h', hnull, add_zero]
    have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
      mem_ae_iff.mpr hnull
    have hconst : ∀ᵐ M ∂w.pbh,
        ENNReal.ofReal (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23)))
          ≤ ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) :=
      hae.mono (fun M hM => ENNReal.ofReal_le_ofReal (bound_le M hM))
    calc ENNReal.ofReal (w.ρDM * (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23))))
        = ENNReal.ofReal (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23))) * w.pbh Set.univ := by
          rw [hU, ENNReal.ofReal_mul w.ρDM_pos.le, mul_comm]
      _ = ∫⁻ _, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23))) ∂w.pbh :=
          (lintegral_const _).symm
      _ ≤ hawkingPower w := by
          unfold hawkingPower
          exact lintegral_mono_ae hconst
  · have hsub : {M : ℝ | 0 < M ∧ lifetime M < 10 ^ 8 * tUniverse}
        ⊆ (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ := by
      intro M hM hIcc
      have h1 := lifetime_mono' (by positivity : (0 : ℝ) ≤ 10 ^ 17) hIcc.1
      have h2 := long_life
      have h3 := hM.2
      linarith
    exact measure_mono_null hsub hnull

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun hR => ?_⟩
  have h1 := hR.1
  have hk : 0 < (1 : ℝ) * (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23))) :=
    mul_pos one_pos (div_pos (by unfold cLight; positivity)
      (mul_pos three_pos (lifetime_pos' _ (by positivity))))
  have h0 : hawkingPower emptyWorld = 0 := by
    show (∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂(0 : Measure ℝ)) = 0
    simp
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [h0, hρ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact absurd h1 (not_le.mpr hk)
