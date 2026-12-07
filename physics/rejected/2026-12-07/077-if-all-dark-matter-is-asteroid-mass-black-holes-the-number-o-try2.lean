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

/-- Number density of black holes (per cm^3): mass density divided by individual mass. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- Hawking mass-loss rate of the black-hole population (g cm^-3 s^-1): since the
lifetime scales as M^3, each hole loses mass at rate M / (3 * lifetime M), and summing
over the number distribution `pbh / M` gives this integral. -/
def hawkingLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / (3 * lifetime M)) ∂w.pbh

/-- At least one hole per 1e23 g of dark matter, at most one per 1e17 g, and the
population evaporates no faster (fractionally) than a single 1e17 g hole. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
  numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17) ∧
  hawkingLossRate w ≤ ENNReal.ofReal (w.ρDM / (3 * lifetime ((10 : ℝ) ^ 17)))

-- @@ Proof
open MeasureTheory

lemma window_ae (w : World) (h : Hypothesis w) :
    ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hfin : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) ≠ ⊤ := by
    rw [h']; exact ENNReal.ofReal_ne_top
  have hc : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc hfin, h']
    exact tsub_eq_zero_of_le w.pbh_le_DM
  rw [ae_iff]
  exact hc

lemma lintegral_le_of_ae (w : World) (f : ℝ → ENNReal) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ᵐ M ∂w.pbh, f M ≤ ENNReal.ofReal c) :
    ∫⁻ M, f M ∂w.pbh ≤ ENNReal.ofReal (c * w.ρDM) := by
  calc ∫⁻ M, f M ∂w.pbh ≤ ∫⁻ _M, ENNReal.ofReal c ∂w.pbh := lintegral_mono_ae hf
    _ = ENNReal.ofReal c * w.pbh Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal w.ρDM :=
        mul_le_mul_of_nonneg_left w.pbh_le_DM zero_le
    _ = ENNReal.ofReal (c * w.ρDM) := (ENNReal.ofReal_mul hc).symm

lemma lintegral_ge_of_ae (w : World) (h : Hypothesis w) (f : ℝ → ENNReal) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ᵐ M ∂w.pbh, ENNReal.ofReal c ≤ f M) :
    ENNReal.ofReal (c * w.ρDM) ≤ ∫⁻ M, f M ∂w.pbh := by
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  calc ENNReal.ofReal (c * w.ρDM) = ENNReal.ofReal c * ENNReal.ofReal w.ρDM :=
        ENNReal.ofReal_mul hc
    _ = ENNReal.ofReal c * w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) := by rw [h']
    _ ≤ ENNReal.ofReal c * w.pbh Set.univ :=
        mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
    _ = ∫⁻ _M, ENNReal.ofReal c ∂w.pbh := (lintegral_const _).symm
    _ ≤ ∫⁻ M, f M ∂w.pbh := lintegral_mono_ae hf

lemma lifetime_pos17 : 0 < 3 * lifetime ((10 : ℝ) ^ 17) := by
  unfold lifetime GNewton hbar cLight; positivity

lemma lifetime_mono {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) :
    lifetime ((10 : ℝ) ^ 17) ≤ lifetime M := by
  unfold lifetime GNewton hbar cLight
  gcongr

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hae := window_ae w h
  have hMpos : ∀ M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23), 0 < M :=
    fun M hM => lt_of_lt_of_le (by positivity) hM.1
  refine ⟨?_, ?_, ?_⟩
  · have e : w.ρDM / 10 ^ 23 = 1 / 10 ^ 23 * w.ρDM := by ring
    rw [e]
    refine lintegral_ge_of_ae w h _ _ (by positivity) ?_
    exact hae.mono fun M hM =>
      ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (hMpos M hM) hM.2)
  · have e : w.ρDM / 10 ^ 17 = 1 / 10 ^ 17 * w.ρDM := by ring
    rw [e]
    refine lintegral_le_of_ae w _ _ (by positivity) ?_
    exact hae.mono fun M hM =>
      ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 10 ^ 17) hM.1)
  · have hp := lifetime_pos17
    have e : w.ρDM / (3 * lifetime ((10 : ℝ) ^ 17))
        = 1 / (3 * lifetime ((10 : ℝ) ^ 17)) * w.ρDM := by ring
    rw [e]
    refine lintegral_le_of_ae w _ _ (one_div_pos.mpr hp).le ?_
    exact hae.mono fun M hM =>
      ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le hp (by linarith [lifetime_mono hM.1]))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have h0 : numberDensity emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (1 / M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  rw [h0] at h1
  have hpos : (0 : ℝ) < emptyWorld.ρDM / 10 ^ 23 := by
    show (0 : ℝ) < 1 / 10 ^ 23
    norm_num
  exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hpos))
