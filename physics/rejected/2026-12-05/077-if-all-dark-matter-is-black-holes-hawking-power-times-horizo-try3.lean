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

/-- Hawking power per gram (erg g^-1 s^-1) of black holes of mass `M`:
with `τ ∝ M^3`, `dM/dt = -M/(3τ)`, so the luminosity per unit mass is `c^2/(3τ)`. -/
def hawkingPowerPerGram (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Horizon area per gram (cm^2 g^-1) of black holes of mass `M`:
one horizon of area `4π r_s^2` for every `M` grams. -/
def horizonAreaPerGram (M : ℝ) : ℝ := 4 * Real.pi * schwarzschildRadius M ^ 2 / M

/-- Total Hawking power per unit volume of the PBH population (erg cm^-3 s^-1). -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPowerPerGram M) ∂w.pbh

/-- Total horizon area per unit volume of the PBH population (cm^-1). -/
def horizonArea (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (horizonAreaPerGram M) ∂w.pbh

/-- `hawkingPowerPerGram M = hawkingCoeff / M^3`. -/
def hawkingCoeff : ℝ :=
  cLight ^ 2 * (hbar * cLight ^ 4) / (3 * (5120 * Real.pi * GNewton ^ 2))

/-- `horizonAreaPerGram M = areaCoeff * M`. -/
def areaCoeff : ℝ := 16 * Real.pi * GNewton ^ 2 / cLight ^ 4

/-- Hawking power density times the cube of horizon-area density is at least
a mass-independent constant times the fourth power of the dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (hawkingCoeff * areaCoeff ^ 3 * w.ρDM ^ 4)
    ≤ hawkingPower w * horizonArea w ^ 3

-- @@ Proof
open MeasureTheory

lemma amgm_quarter (y : ℝ) (hy : 0 < y) : 1 ≤ 1 / (4 * y ^ 3) + 3 * y / 4 := by
  have h4 : 0 < 4 * y ^ 3 := by positivity
  rw [div_add_div _ _ (ne_of_gt h4) (by norm_num : (4:ℝ) ≠ 0), le_div_iff₀ (by positivity)]
  have hq : 0 ≤ 3 * y ^ 2 + 2 * y + 1 := by positivity
  nlinarith [mul_nonneg (sq_nonneg (y - 1)) hq]

lemma support_of_hyp (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))ᶜ = 0 ∧
      w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
  have hadd : w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))
      + w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))ᶜ = w.pbh Set.univ :=
    measure_add_measure_compl measurableSet_Icc
  have hle := w.pbh_le_DM
  have hH : w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23)) = ENNReal.ofReal w.ρDM := h
  have hfin : w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23)) ≠ ⊤ := by
    rw [hH]; exact ENNReal.ofReal_ne_top
  have h1 : w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))
      + w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))ᶜ
      ≤ w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23)) + 0 := by
    rw [add_zero, hadd, hH]; exact hle
  have h2 := (ENNReal.add_le_add_iff_left hfin).mp h1
  have h3 : w.pbh (Set.Icc ((10:ℝ) ^ 17) ((10:ℝ) ^ 23))ᶜ = 0 := le_zero_iff.mp h2
  refine ⟨h3, ?_⟩
  rw [← hadd, h3, add_zero, hH]

lemma core (μ : Measure ℝ) (ρ k a L U : ℝ) (hρ : 0 < ρ) (hk : 0 < k) (ha : 0 < a)
    (hL : 0 < L) (hsupp : μ (Set.Icc L U)ᶜ = 0) (huniv : μ Set.univ = ENNReal.ofReal ρ)
    (f g : ℝ → ℝ) (hf : ∀ M, 0 < M → f M = k / M ^ 3) (hg : ∀ M, 0 < M → g M = a * M)
    (hfm : Measurable f) :
    ENNReal.ofReal (k * a ^ 3 * ρ ^ 4) ≤
      (∫⁻ M, ENNReal.ofReal (f M) ∂μ) * (∫⁻ M, ENNReal.ofReal (g M) ∂μ) ^ 3 := by
  have hae : ∀ᵐ M ∂μ, M ∈ Set.Icc L U := by
    rw [ae_iff]; exact hsupp
  have hμfin : μ Set.univ ≠ ⊤ := by rw [huniv]; exact ENNReal.ofReal_ne_top
  have hμ0 : μ Set.univ ≠ 0 := by
    rw [huniv]; exact (ENNReal.ofReal_pos.mpr hρ).ne'
  obtain ⟨X, hX⟩ : ∃ X, X = ∫⁻ M, ENNReal.ofReal (f M) ∂μ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫⁻ M, ENNReal.ofReal (g M) ∂μ := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have hYle : Y ≤ ENNReal.ofReal (a * U) * μ Set.univ := by
    rw [hY, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hae] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hL hM.1
    rw [hg M hM0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM.2 ha.le)
  have hYge : ENNReal.ofReal (a * L) * μ Set.univ ≤ Y := by
    rw [hY, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hae] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hL hM.1
    rw [hg M hM0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM.1 ha.le)
  have hXle : X ≤ ENNReal.ofReal (k / L ^ 3) * μ Set.univ := by
    rw [hX, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hae] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hL hM.1
    have hLM : L ≤ M := hM.1
    rw [hf M hM0]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hYtop : Y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin) hYle
  have hXtop : X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin) hXle
  have hY0 : Y ≠ 0 := by
    have hpos : 0 < ENNReal.ofReal (a * L) * μ Set.univ :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos ha hL)).ne' hμ0
    exact (lt_of_lt_of_le hpos hYge).ne'
  obtain ⟨B, hB⟩ : ∃ B, B = Y.toReal := ⟨_, rfl⟩
  obtain ⟨Xr, hXr⟩ : ∃ Xr, Xr = X.toReal := ⟨_, rfl⟩
  have hBpos : 0 < B := by rw [hB]; exact ENNReal.toReal_pos hY0 hYtop
  have hXr0 : 0 ≤ Xr := by rw [hXr]; exact ENNReal.toReal_nonneg
  have hBY : ENNReal.ofReal B = Y := by rw [hB]; exact ENNReal.ofReal_toReal hYtop
  have hXX : ENNReal.ofReal Xr = X := by rw [hXr]; exact ENNReal.ofReal_toReal hXtop
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = B ^ 3 / (4 * a ^ 3 * ρ ^ 3 * k) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 3 * ρ / (4 * B) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hpt : ∀ᵐ M ∂μ,
      (1 : ENNReal) ≤ ENNReal.ofReal (α * f M) + ENNReal.ofReal (β * g M) := by
    filter_upwards [hae] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hL hM.1
    rw [hf M hM0, hg M hM0]
    have hy : 0 < a * ρ * M / B := by positivity
    have key := amgm_quarter (a * ρ * M / B) hy
    have hB0 : B ≠ 0 := hBpos.ne'
    have hM0' : M ≠ 0 := hM0.ne'
    have ha0 : a ≠ 0 := ha.ne'
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hk0 : k ≠ 0 := hk.ne'
    have e1 : α * (k / M ^ 3) = 1 / (4 * (a * ρ * M / B) ^ 3) := by
      rw [hα]
      field_simp
    have e2 : β * (a * M) = 3 * (a * ρ * M / B) / 4 := by
      rw [hβ]
      field_simp
    have h1 : 0 ≤ α * (k / M ^ 3) :=
      mul_nonneg hα0 (div_nonneg hk.le (pow_nonneg hM0.le 3))
    have h2 : 0 ≤ β * (a * M) := mul_nonneg hβ0 (mul_nonneg ha.le hM0.le)
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [e1, e2]
    exact key
  have hint : ENNReal.ofReal ρ ≤ ENNReal.ofReal α * X + ENNReal.ofReal β * Y := by
    calc ENNReal.ofReal ρ = ∫⁻ _M, (1 : ENNReal) ∂μ := by
            rw [lintegral_const, one_mul, huniv]
      _ ≤ ∫⁻ M, (ENNReal.ofReal (α * f M) + ENNReal.ofReal (β * g M)) ∂μ :=
            lintegral_mono_ae hpt
      _ = (∫⁻ M, ENNReal.ofReal (α * f M) ∂μ) + ∫⁻ M, ENNReal.ofReal (β * g M) ∂μ :=
            lintegral_add_left (hfm.const_mul α).ennreal_ofReal _
      _ = ENNReal.ofReal α * X + ENNReal.ofReal β * Y := by
            rw [hX, hY, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            · apply lintegral_congr
              intro M
              exact ENNReal.ofReal_mul hα0
            · apply lintegral_congr
              intro M
              exact ENNReal.ofReal_mul hβ0
  rw [← hXX, ← hBY] at hint
  rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hβ0,
    ← ENNReal.ofReal_add (mul_nonneg hα0 hXr0) (mul_nonneg hβ0 hBpos.le)] at hint
  have hreal : ρ ≤ α * Xr + β * B :=
    (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hα0 hXr0) (mul_nonneg hβ0 hBpos.le))).mp hint
  have hβB : β * B = 3 * ρ / 4 := by
    rw [hβ, div_mul_eq_mul_div, mul_div_mul_right _ _ hBpos.ne']
  have hc : 0 < 4 * a ^ 3 * ρ ^ 3 * k := by positivity
  have hαc : α * (4 * a ^ 3 * ρ ^ 3 * k) = B ^ 3 := by
    rw [hα]; exact div_mul_cancel₀ _ hc.ne'
  have h1 : ρ / 4 ≤ α * Xr := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hc.le
  have h3 : α * Xr * (4 * a ^ 3 * ρ ^ 3 * k) = Xr * B ^ 3 := by
    rw [← hαc]; ring
  rw [← hXX, ← hBY, ← ENNReal.ofReal_pow hBpos.le, ← ENNReal.ofReal_mul hXr0]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [h2, h3]

lemma hawking_eq (M : ℝ) (hM : 0 < M) : hawkingPowerPerGram M = hawkingCoeff / M ^ 3 := by
  have hG : GNewton ≠ 0 := by unfold GNewton; norm_num
  have hc : cLight ≠ 0 := by unfold cLight; norm_num
  have hh : hbar ≠ 0 := by unfold hbar; norm_num
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM0 : M ≠ 0 := hM.ne'
  unfold hawkingPowerPerGram lifetime hawkingCoeff
  field_simp

lemma area_eq (M : ℝ) (hM : 0 < M) : horizonAreaPerGram M = areaCoeff * M := by
  have hc : cLight ≠ 0 := by unfold cLight; norm_num
  have hM0 : M ≠ 0 := hM.ne'
  unfold horizonAreaPerGram schwarzschildRadius areaCoeff
  field_simp
  ring

lemma hawking_meas : Measurable hawkingPowerPerGram := by
  show Measurable (fun M : ℝ =>
    cLight ^ 2 / (3 * (5120 * Real.pi * GNewton ^ 2 * M ^ 3 / (hbar * cLight ^ 4))))
  fun_prop

lemma hawkingCoeff_pos : 0 < hawkingCoeff := by
  unfold hawkingCoeff cLight hbar GNewton; positivity

lemma areaCoeff_pos : 0 < areaCoeff := by
  unfold areaCoeff cLight GNewton; positivity

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hsupp, huniv⟩ := support_of_hyp w h
  exact core w.pbh w.ρDM hawkingCoeff areaCoeff ((10:ℝ) ^ 17) ((10:ℝ) ^ 23)
    w.ρDM_pos hawkingCoeff_pos areaCoeff_pos (by positivity) hsupp huniv
    hawkingPowerPerGram horizonAreaPerGram hawking_eq area_eq hawking_meas

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  intro h
  have h0 : hawkingPower emptyWorld = 0 := by
    simp [hawkingPower, emptyWorld]
  have h3 : 0 < emptyWorld.ρDM := emptyWorld.ρDM_pos
  have hpos : 0 < hawkingCoeff * areaCoeff ^ 3 * emptyWorld.ρDM ^ 4 :=
    mul_pos (mul_pos hawkingCoeff_pos (pow_pos areaCoeff_pos 3)) (pow_pos h3 4)
  unfold Result at h
  rw [h0, zero_mul] at h
  exact absurd (le_zero_iff.mp h) (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
