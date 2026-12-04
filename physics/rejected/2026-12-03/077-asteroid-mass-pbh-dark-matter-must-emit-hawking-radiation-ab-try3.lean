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

/-- Hawking power (erg/s) of a black hole of mass `M` grams, consistent with
`lifetime`: P = M c^2 / (3 * lifetime M). -/
def hawkingPower (M : ℝ) : ℝ := M * cLight ^ 2 / (3 * lifetime M)

/-- Hawking power radiated per unit volume by the PBH population:
integral of P(M)/M against the PBH mass density. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂w.pbh

/-- Guaranteed Hawking glow: dark matter radiates at least 1e-27 of its rest
energy per cosmic age. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 27 * tUniverse)) ≤ hawkingEmissivity w

-- @@ Proof
open MeasureTheory

lemma lifetime_pos {M : ℝ} (hM : 0 < M) : 0 < lifetime M := by
  unfold lifetime GNewton hbar cLight; positivity

lemma lifetime_mono {M N : ℝ} (hM : 0 < M) (h : M ≤ N) : lifetime M ≤ lifetime N := by
  have h3 : M ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hM.le h 3
  have hc : 0 ≤ 5120 * Real.pi * GNewton ^ 2 := by unfold GNewton; positivity
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc) (inv_nonneg.mpr hden.le)

lemma lifetime_le : 3 * lifetime ((10 : ℝ) ^ 23) ≤ 10 ^ 27 * tUniverse := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [mul_div_assoc', div_le_iff₀ hden]
  have key : 3 * (5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 * 4)
      ≤ 10 ^ 27 * tUniverse * (hbar * cLight ^ 4) := by
    unfold tUniverse hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

lemma pointwise {M : ℝ} (hM : M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) :
    cLight ^ 2 / (10 ^ 27 * tUniverse) ≤ hawkingPower M / M := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have hL : 0 < lifetime M := lifetime_pos hM0
  have hMne : M ≠ 0 := hM0.ne'
  have hLne : lifetime M ≠ 0 := hL.ne'
  have hle : 3 * lifetime M ≤ 10 ^ 27 * tUniverse :=
    le_trans (by linarith [lifetime_mono hM0 hM.2]) lifetime_le
  have heq : hawkingPower M / M = cLight ^ 2 / (3 * lifetime M) := by
    unfold hawkingPower
    field_simp
    try ring
  rw [heq]
  have hc2 : 0 < cLight ^ 2 := by unfold cLight; positivity
  have htU : 0 < (10 : ℝ) ^ 27 * tUniverse := by unfold tUniverse; positivity
  have h3L : 0 < 3 * lifetime M := by linarith
  rw [div_le_div_iff₀ htU h3L]
  exact mul_le_mul_of_nonneg_left hle hc2.le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Result hawkingEmissivity
  have hk : 0 ≤ cLight ^ 2 / (10 ^ 27 * tUniverse) := by
    unfold cLight tUniverse; positivity
  have h1 : ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 27 * tUniverse))
      = ∫⁻ _M in Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23),
          ENNReal.ofReal (cLight ^ 2 / (10 ^ 27 * tUniverse)) ∂w.pbh := by
    rw [setLIntegral_const, hH, ← ENNReal.ofReal_mul hk]
    congr 1
    ring
  rw [h1]
  calc _ ≤ ∫⁻ M in Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23),
          ENNReal.ofReal (hawkingPower M / M) ∂w.pbh := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall
          (fun M hM => ENNReal.ofReal_le_ofReal (pointwise hM))
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  unfold Result hawkingEmissivity
  show ¬ ENNReal.ofReal (1 * cLight ^ 2 / (10 ^ 27 * tUniverse))
      ≤ ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂(0 : Measure ℝ)
  rw [lintegral_zero_measure, not_le, ENNReal.ofReal_pos]
  unfold cLight tUniverse
  positivity
