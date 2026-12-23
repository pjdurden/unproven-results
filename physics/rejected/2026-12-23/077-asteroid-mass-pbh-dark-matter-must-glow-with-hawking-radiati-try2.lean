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

/-- Hawking power per gram (erg s^-1 g^-1) of a hole of mass `M`: the lifetime law
τ = M^3/(3A) comes from dM/dt = -A/M^2, so P = c^2 A / M^2 = c^2 M / (3 τ). -/
def specificPower (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Hawking power per unit volume (erg s^-1 cm^-3) radiated by the PBH population. -/
def darkEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

/-- Dark matter glows: its Hawking emissivity lies between 2e-24 and 4e-6 erg/s
per gram of dark matter. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM) ≤ darkEmissivity w ∧
    darkEmissivity w ≤ ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM)

-- @@ Proof
open MeasureTheory

def window : Set ℝ := Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)

lemma life_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lifetime a ≤ lifetime b := by
  unfold lifetime
  have hK : 0 ≤ 5120 * Real.pi * GNewton ^ 2 := by unfold GNewton; positivity
  have hden : 0 ≤ hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  apply div_le_div_of_nonneg_right _ hden
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 3) hK

lemma life_hi : lifetime ((10 : ℝ) ^ 23) ≤ (11 : ℝ) * 10 ^ 43 := by
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [div_le_iff₀ hden]
  have key : 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 * 4
      ≤ (11 : ℝ) * 10 ^ 43 * (hbar * cLight ^ 4) := by
    unfold hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 23) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

lemma life_lo : (8 : ℝ) * 10 ^ 25 ≤ lifetime ((10 : ℝ) ^ 17) := by
  have hπ : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hden : 0 < hbar * cLight ^ 4 := by unfold hbar cLight; positivity
  unfold lifetime
  rw [le_div_iff₀ hden]
  have key : (8 : ℝ) * 10 ^ 25 * (hbar * cLight ^ 4)
      ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 * 3 := by
    unfold hbar cLight GNewton; norm_num
  have hpos : 0 ≤ 5120 * GNewton ^ 2 * ((10 : ℝ) ^ 17) ^ 3 := by
    unfold GNewton; positivity
  have h2 := mul_le_mul_of_nonneg_left hπ hpos
  nlinarith [key, h2]

lemma cLight_sq : cLight ^ 2 = (898800400000000000000 : ℝ) := by
  unfold cLight; norm_num

lemma sp_lo {τ : ℝ} (hτ : 0 < τ) (h : τ ≤ (11 : ℝ) * 10 ^ 43) :
    (2 : ℝ) / 10 ^ 24 ≤ cLight ^ 2 / (3 * τ) := by
  rw [le_div_iff₀ (by linarith), cLight_sq]
  have h1 : (2 : ℝ) / 10 ^ 24 * (3 * τ) ≤ 2 / 10 ^ 24 * (3 * ((11 : ℝ) * 10 ^ 43)) := by
    gcongr
  have h3 : (2 : ℝ) / 10 ^ 24 * (3 * ((11 : ℝ) * 10 ^ 43)) ≤ 898800400000000000000 := by
    norm_num
  exact h1.trans h3

lemma sp_hi {τ : ℝ} (hτ : (8 : ℝ) * 10 ^ 25 ≤ τ) :
    cLight ^ 2 / (3 * τ) ≤ (4 : ℝ) / 10 ^ 6 := by
  have hτpos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  rw [div_le_iff₀ (by linarith), cLight_sq]
  have h1 : (898800400000000000000 : ℝ) ≤ 4 / 10 ^ 6 * (3 * ((8 : ℝ) * 10 ^ 25)) := by
    norm_num
  have h2 : (4 : ℝ) / 10 ^ 6 * (3 * ((8 : ℝ) * 10 ^ 25)) ≤ 4 / 10 ^ 6 * (3 * τ) := by
    gcongr
  exact h1.trans h2

lemma hbounds : ∀ M ∈ window,
    (2 : ℝ) / 10 ^ 24 ≤ specificPower M ∧ specificPower M ≤ (4 : ℝ) / 10 ^ 6 := by
  intro M hM
  have hM1 : (10 : ℝ) ^ 17 ≤ M := hM.1
  have hM2 : M ≤ (10 : ℝ) ^ 23 := hM.2
  have hpos : 0 < M := lt_of_lt_of_le (by norm_num) hM1
  have hlo : (8 : ℝ) * 10 ^ 25 ≤ lifetime M :=
    life_lo.trans (life_mono (by norm_num) hM1)
  have hhi : lifetime M ≤ (11 : ℝ) * 10 ^ 43 := (life_mono hpos hM2).trans life_hi
  exact ⟨sp_lo (lt_of_lt_of_le (by norm_num) hlo) hhi, sp_hi hlo⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  classical
  intro w h
  have h' : w.pbh window = ENNReal.ofReal w.ρDM := h
  have hS : MeasurableSet window := measurableSet_Icc
  have hcompl : w.pbh windowᶜ = 0 := by
    have hsum := measure_add_measure_compl (μ := w.pbh) hS
    have hfin : w.pbh window ≠ ⊤ := by rw [h']; exact ENNReal.ofReal_ne_top
    have hle : w.pbh window + w.pbh windowᶜ ≤ w.pbh window + 0 := by
      rw [hsum, add_zero, h']; exact w.pbh_le_DM
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfin).mp hle)
  constructor
  · calc ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM)
          = ENNReal.ofReal (2 / 10 ^ 24) * w.pbh window := by
            rw [ENNReal.ofReal_mul (by norm_num), h']
      _ = ∫⁻ M, window.indicator (fun _ => ENNReal.ofReal (2 / 10 ^ 24)) M ∂w.pbh :=
            (lintegral_indicator_const hS _).symm
      _ ≤ darkEmissivity w := by
            apply lintegral_mono
            intro M
            rw [Set.indicator_apply]
            split_ifs with hM
            · exact ENNReal.ofReal_le_ofReal (hbounds M hM).1
            · simp
  · have hae : ∀ᵐ M ∂w.pbh, M ∈ window := by
      rw [ae_iff]; exact hcompl
    calc darkEmissivity w ≤ ∫⁻ _M, ENNReal.ofReal (4 / 10 ^ 6) ∂w.pbh := by
          apply lintegral_mono_ae
          filter_upwards [hae] with M hM
          exact ENNReal.ofReal_le_ofReal (hbounds M hM).2
      _ = ENNReal.ofReal (4 / 10 ^ 6) * w.pbh Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (4 / 10 ^ 6) * ENNReal.ofReal w.ρDM := by
          gcongr
          exact w.pbh_le_DM
      _ = ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM) := (ENNReal.ofReal_mul (by norm_num)).symm

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have h0 : darkEmissivity emptyWorld = 0 := by
    show ∫⁻ M, ENNReal.ofReal (specificPower M) ∂(0 : Measure ℝ) = 0
    exact lintegral_zero_measure _
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, hρ] at h1
  norm_num at h1
