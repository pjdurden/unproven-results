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

/-- Mass-weighted first moment of the PBH mass function, ∫ M dρ(M), in g^2 cm^-3. -/
def massMoment (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal M ∂w.pbh

/-- Number density of PBHs, ∫ dρ(M) / M, in cm^-3. -/
def numberDensity (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- Dispersity bound: (∫ M dρ) * (∫ dρ / M) ≤ 250001 * ρDM^2, i.e. the
mass-weighted mean hole mass is at most 250001 times the mean mass per hole. -/
def Result (w : World) : Prop :=
  massMoment w * numberDensity w ≤ ENNReal.ofReal (250001 * w.ρDM ^ 2)

-- @@ Proof
open MeasureTheory

lemma kant_pointwise (a b M : ℝ) (ha : 0 < a) (h1 : a ≤ M) (h2 : M ≤ b) :
    M + a * b * (1 / M) ≤ a + b := by
  have hM : 0 < M := lt_of_lt_of_le ha h1
  have hd : a * b / M ≤ a + b - M := by
    rw [div_le_iff₀ hM]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have he : a * b * (1 / M) = a * b / M := by ring
  linarith

lemma real_bound (a b ρ x y K : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hρ : 0 ≤ ρ) (hK : (a + b) ^ 2 ≤ K * (4 * (a * b)))
    (h : x + a * b * y ≤ (a + b) * ρ) : x * y ≤ K * ρ ^ 2 := by
  have hab : 0 < 4 * (a * b) := mul_pos (by norm_num) (mul_pos ha hb)
  have hs0 : 0 ≤ x + a * b * y := add_nonneg hx (mul_nonneg (mul_pos ha hb).le hy)
  have h4 : 4 * (a * b) * (x * y) ≤ (x + a * b * y) * (x + a * b * y) := by
    nlinarith [sq_nonneg (x - a * b * y)]
  have h5 := mul_self_le_mul_self hs0 h
  have h6 : (a + b) ^ 2 * ρ ^ 2 ≤ K * (4 * (a * b)) * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right hK (sq_nonneg ρ)
  have key : 4 * (a * b) * (x * y) ≤ 4 * (a * b) * (K * ρ ^ 2) := by
    nlinarith [h4, h5, h6]
  exact le_of_mul_le_mul_left key hab

lemma integrated (μ : Measure ℝ) (a b : ℝ) (ha : 0 < a)
    (hae : ∀ᵐ M ∂μ, M ∈ Set.Icc a b) :
    ∫⁻ M, ENNReal.ofReal M ∂μ + ENNReal.ofReal (a * b) * ∫⁻ M, ENNReal.ofReal (1 / M) ∂μ
      ≤ ENNReal.ofReal (a + b) * μ Set.univ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ENNReal.measurable_ofReal, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hae] with M hM
  show ENNReal.ofReal M + ENNReal.ofReal (a * b) * ENNReal.ofReal (1 / M)
    ≤ ENNReal.ofReal (a + b)
  have hMpos : 0 < M := lt_of_lt_of_le ha hM.1
  have hb : 0 < b := lt_of_lt_of_le hMpos hM.2
  rw [← ENNReal.ofReal_mul (mul_pos ha hb).le,
    ← ENNReal.ofReal_add hMpos.le (mul_nonneg (mul_pos ha hb).le (one_div_nonneg.2 hMpos.le))]
  exact ENNReal.ofReal_le_ofReal (kant_pointwise a b M ha hM.1 hM.2)

lemma compl_null (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have h' : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have h1 := measure_add_measure_compl (μ := w.pbh)
    (measurableSet_Icc : MeasurableSet (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23)))
  rw [h'] at h1
  have h3 : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ ENNReal.ofReal w.ρDM + 0 := by
    rw [add_zero, h1]; exact w.pbh_le_DM
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hc := compl_null w h
  have hae : ∀ᵐ M ∂w.pbh, M ∈ Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) := by
    rw [ae_iff]; exact hc
  have hint := integrated w.pbh ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) (by positivity) hae
  have hU : ENNReal.ofReal ((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) * w.pbh Set.univ
      ≤ ENNReal.ofReal (((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) * w.ρDM) := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (10 : ℝ) ^ 17 + (10 : ℝ) ^ 23 by positivity)]
    have h0 := w.pbh_le_DM
    gcongr
  have hall : massMoment w + ENNReal.ofReal ((10 : ℝ) ^ 17 * (10 : ℝ) ^ 23) * numberDensity w
      ≤ ENNReal.ofReal (((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) * w.ρDM) := hint.trans hU
  have hne : ENNReal.ofReal ((10 : ℝ) ^ 17 * (10 : ℝ) ^ 23) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hItop : massMoment w ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hall
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hall)
  have hJtop : numberDensity w ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hne, add_top] at hall
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hall)
  obtain ⟨x, hx, eI⟩ : ∃ x : ℝ, 0 ≤ x ∧ massMoment w = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hItop).symm⟩
  obtain ⟨y, hy, eJ⟩ : ∃ y : ℝ, 0 ≤ y ∧ numberDensity w = ENNReal.ofReal y :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hJtop).symm⟩
  rw [eI, eJ] at hall
  rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 by positivity),
    ← ENNReal.ofReal_add hx
      (mul_nonneg (show (0 : ℝ) ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 by positivity) hy)] at hall
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_pos (show (0 : ℝ) < (10 : ℝ) ^ 17 + (10 : ℝ) ^ 23 by positivity) w.ρDM_pos).le).1 hall
  unfold Result
  rw [eI, eJ, ← ENNReal.ofReal_mul hx]
  apply ENNReal.ofReal_le_ofReal
  exact real_bound ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23) w.ρDM x y 250001
    (by positivity) (by positivity) hx hy w.ρDM_pos.le (by norm_num) hreal

lemma dirac_null (a : ℝ) (s : Set ℝ) (h : a ∉ s) : Measure.dirac a s = 0 := by
  rw [Measure.dirac_apply, Set.indicator_apply_eq_zero]
  intro ha
  exact absurd ha h

lemma not_mem_Iic_of_pos {M : ℝ} (h : 0 < M) : M ∉ Set.Iic (0 : ℝ) :=
  fun hM => absurd (Set.mem_Iic.mp hM) (not_le.mpr h)

lemma not_mem_survive {M : ℝ} (h : tUniverse ≤ lifetime M) :
    M ∉ {M : ℝ | 0 < M ∧ lifetime M < tUniverse} :=
  fun hM => absurd hM.2 (not_lt.mpr h)

lemma lifetime_eq (M : ℝ) : lifetime M = lifetime 1 * M ^ 3 := by
  unfold lifetime; ring

lemma lifetime_one_nonneg : 0 ≤ lifetime 1 := by
  unfold lifetime GNewton hbar cLight; positivity

lemma lifetime_mono {M N : ℝ} (h0 : 0 ≤ M) (h : M ≤ N) : lifetime M ≤ lifetime N := by
  have hL := lifetime_one_nonneg
  have h3 : M ^ 3 ≤ N ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h)
      (add_nonneg (add_nonneg (sq_nonneg N) (mul_nonneg h0 (h0.trans h))) (sq_nonneg M))]
  rw [lifetime_eq M, lifetime_eq N]
  exact mul_le_mul_of_nonneg_left h3 hL

lemma lifetime_40 : tUniverse ≤ lifetime ((10 : ℝ) ^ 40) :=
  lifetime_ge.trans (lifetime_mono (by positivity) (by norm_num))

lemma ofReal_two_eq : ENNReal.ofReal 2 = 1 + 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one,
    ENNReal.ofReal_one]

/-- All dark matter in PBHs, half at 1e20 g and half at 1e40 g. -/
def twoWorld : World where
  ρDM := 2
  ρDM_pos := two_pos
  pbh := Measure.dirac ((10 : ℝ) ^ 20) + Measure.dirac ((10 : ℝ) ^ 40)
  pbh_le_DM := by
    simp only [Measure.add_apply, measure_univ, ofReal_two_eq, le_refl]
  pbh_pos_mass := by
    rw [Measure.add_apply,
      dirac_null ((10 : ℝ) ^ 20) (Set.Iic 0) (not_mem_Iic_of_pos (by positivity)),
      dirac_null ((10 : ℝ) ^ 40) (Set.Iic 0) (not_mem_Iic_of_pos (by positivity)), add_zero]
  pbh_survive := by
    rw [Measure.add_apply,
      dirac_null ((10 : ℝ) ^ 20) {M : ℝ | 0 < M ∧ lifetime M < tUniverse}
        (not_mem_survive lifetime_ge),
      dirac_null ((10 : ℝ) ^ 40) {M : ℝ | 0 < M ∧ lifetime M < tUniverse}
        (not_mem_survive lifetime_40), add_zero]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoWorld, ?_⟩
  intro hR
  have hR' : massMoment twoWorld * numberDensity twoWorld
      ≤ ENNReal.ofReal (250001 * 2 ^ 2) := hR
  have hm : ENNReal.ofReal ((10 : ℝ) ^ 40) ≤ massMoment twoWorld := by
    show ENNReal.ofReal ((10 : ℝ) ^ 40) ≤ ∫⁻ M, ENNReal.ofReal M
      ∂(Measure.dirac ((10 : ℝ) ^ 20) + Measure.dirac ((10 : ℝ) ^ 40))
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    exact le_add_self
  have hn : ENNReal.ofReal (1 / (10 : ℝ) ^ 20) ≤ numberDensity twoWorld := by
    show ENNReal.ofReal (1 / (10 : ℝ) ^ 20) ≤ ∫⁻ M, ENNReal.ofReal (1 / M)
      ∂(Measure.dirac ((10 : ℝ) ^ 20) + Measure.dirac ((10 : ℝ) ^ 40))
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    exact le_self_add
  have h1 : ENNReal.ofReal ((10 : ℝ) ^ 40) * ENNReal.ofReal (1 / (10 : ℝ) ^ 20)
      ≤ massMoment twoWorld * numberDensity twoWorld := by
    gcongr
  have h2 := h1.trans hR'
  rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (10 : ℝ) ^ 40 by positivity),
    ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 250001 * 2 ^ 2 by norm_num)] at h2
  norm_num at h2
