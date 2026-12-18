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

/-- Shortest visible wavelength, cm (400 nm). -/
def violetWavelength : ℝ := 4 / 10 ^ 5

/-- Square of the Einstein radius (cm^2) of a point lens of mass `M` grams, with
effective lens distance `D = D_l D_ls / D_s` in cm. -/
def einsteinRadiusSq (M D : ℝ) : ℝ := 4 * GNewton * M * D / cLight ^ 2

/-- Microlensing optical depth per unit path length (cm^-1) contributed by black
holes whose Schwarzschild radius is smaller than a violet-light wavelength:
number density per gram `1/M` times the Einstein cross section `π R_E^2`. -/
def subWavelengthOpticalDepth (w : World) (D : ℝ) : ENNReal :=
  ∫⁻ M in {M : ℝ | 0 < M ∧ schwarzschildRadius M < violetWavelength},
    ENNReal.ofReal (Real.pi * einsteinRadiusSq M D / M) ∂w.pbh

/-- The lensing optical depth from sub-wavelength black holes already equals the
universal value `4 π G D ρ_DM / c^2`, for every lens distance. -/
def Result (w : World) : Prop :=
  ∀ D : ℝ, 0 < D → subWavelengthOpticalDepth w D =
    ENNReal.ofReal (4 * Real.pi * GNewton * D * w.ρDM / cLight ^ 2)

-- @@ Proof
open MeasureTheory

lemma rs_window {M : ℝ} (h : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    0 < M ∧ schwarzschildRadius M < violetWavelength := by
  obtain ⟨h1, h2⟩ := h
  have hpos : 0 < M := lt_of_lt_of_le (by positivity) h1
  refine ⟨hpos, ?_⟩
  have hc : (0 : ℝ) < cLight ^ 2 := by unfold cLight; positivity
  unfold schwarzschildRadius
  rw [div_lt_iff₀ hc]
  unfold violetWavelength GNewton cLight
  norm_num at h2 ⊢
  linarith

lemma pbh_univ_eq (w : World) (hH : Hypothesis w) :
    w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
  have hH' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := hH
  have hmono := measure_mono (μ := w.pbh)
    (Set.subset_univ (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)))
  rw [hH'] at hmono
  exact le_antisymm w.pbh_le_DM hmono

lemma pbh_compl_window (w : World) (hH : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have hH' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := hH
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [hH']; exact ENNReal.ofReal_ne_top
  rw [measure_compl measurableSet_Icc hfin, hH', pbh_univ_eq w hH, tsub_self]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH D hD
  have hnull := pbh_compl_window w hH
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) :=
    mem_ae_iff.mpr hnull
  have hS : w.pbh.restrict
      {M : ℝ | 0 < M ∧ schwarzschildRadius M < violetWavelength} = w.pbh :=
    Measure.restrict_eq_self_of_ae_mem (hae.mono fun M hM => rs_window hM)
  have hconst : ∀ᵐ M ∂w.pbh,
      ENNReal.ofReal (Real.pi * einsteinRadiusSq M D / M)
        = ENNReal.ofReal (4 * Real.pi * GNewton * D / cLight ^ 2) := by
    refine hae.mono fun M hM => ?_
    have hMpos : 0 < M := (rs_window hM).1
    have hM' : M ≠ 0 := ne_of_gt hMpos
    congr 1
    show Real.pi * (4 * GNewton * M * D / cLight ^ 2) / M
      = 4 * Real.pi * GNewton * D / cLight ^ 2
    rw [div_eq_iff hM']
    ring
  have hnn : 0 ≤ 4 * Real.pi * GNewton * D / cLight ^ 2 := by
    unfold GNewton cLight; positivity
  unfold subWavelengthOpticalDepth
  rw [hS, lintegral_congr_ae hconst, lintegral_const, pbh_univ_eq w hH,
    ← ENNReal.ofReal_mul hnn]
  congr 1
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, fun h => ?_⟩
  have hp : emptyWorld.pbh = 0 := rfl
  have h1 := h 1 one_pos
  unfold subWavelengthOpticalDepth at h1
  rw [hp, Measure.restrict_zero, lintegral_zero_measure] at h1
  have hpos : 0 < 4 * Real.pi * GNewton * 1 * emptyWorld.ρDM / cLight ^ 2 := by
    show 0 < 4 * Real.pi * GNewton * 1 * 1 / cLight ^ 2
    unfold GNewton cLight
    positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne h1
