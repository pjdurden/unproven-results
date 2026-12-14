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

/-- Number density of black holes (cm^-3): PBH density at mass `M` contributes `1/M` holes per gram. -/
def numberDensity (w : World) : ℝ :=
  (∫⁻ M, ENNReal.ofReal M⁻¹ ∂w.pbh).toReal

/-- First mass moment `∫ M dρ` (g^2 cm^-3); divided by the density it is the
mass-weighted mean black-hole mass. -/
def massMoment (w : World) : ℝ :=
  (∫⁻ M, ENNReal.ofReal M ∂w.pbh).toReal

/-- The ratio of mass-weighted to number-weighted mean BH mass,
`numberDensity * massMoment / ρDM^2`, lies between 1 and the Kantorovich
constant `(a+b)^2/(4ab)` of the window. -/
def Result (w : World) : Prop :=
  w.ρDM ^ 2 ≤ numberDensity w * massMoment w ∧
  numberDensity w * massMoment w ≤
    ((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) ^ 2 / (4 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23) * w.ρDM ^ 2

-- @@ Proof
open MeasureTheory

lemma compl_null (w : World) (h : Hypothesis w) :
    w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = 0 := by
  have hadd : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = w.pbh Set.univ :=
    measure_add_measure_compl measurableSet_Icc
  have hle := w.pbh_le_DM
  rw [← hadd] at hle
  unfold Hypothesis at h
  rw [h] at hle
  have h2 : ENNReal.ofReal w.ρDM + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ
      ≤ ENNReal.ofReal w.ρDM + 0 := by rwa [add_zero]
  have h3 := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h2
  exact nonpos_iff_eq_zero.mp h3

lemma ae_window (w : World) (h : Hypothesis w) :
    ∀ᵐ M ∂w.pbh, (10 : ℝ) ^ 17 ≤ M ∧ M ≤ (10 : ℝ) ^ 23 := by
  rw [ae_iff]
  refine measure_mono_null ?_ (compl_null w h)
  intro M hM
  exact hM

lemma univ_eq (w : World) (h : Hypothesis w) :
    w.pbh Set.univ = ENNReal.ofReal w.ρDM := by
  have hadd : w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))
      + w.pbh (Set.Icc ((10 : ℝ) ^ 17) ((10 : ℝ) ^ 23))ᶜ = w.pbh Set.univ :=
    measure_add_measure_compl measurableSet_Icc
  rw [← hadd, compl_null w h, add_zero]
  exact h

lemma lint_ne_top (w : World) (h : Hypothesis w) {f : ℝ → ENNReal} {C : ℝ}
    (hf : ∀ᵐ M ∂w.pbh, f M ≤ ENNReal.ofReal C) : ∫⁻ M, f M ∂w.pbh ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hf)
  rw [lintegral_const, univ_eq w h]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma X_ne_top (w : World) (h : Hypothesis w) : ∫⁻ M, ENNReal.ofReal M ∂w.pbh ≠ ⊤ := by
  apply lint_ne_top w h (C := (10 : ℝ) ^ 23)
  filter_upwards [ae_window w h] with M hM
  exact ENNReal.ofReal_le_ofReal hM.2

lemma N_ne_top (w : World) (h : Hypothesis w) : ∫⁻ M, ENNReal.ofReal M⁻¹ ∂w.pbh ≠ ⊤ := by
  apply lint_ne_top w h (C := ((10 : ℝ) ^ 17)⁻¹)
  filter_upwards [ae_window w h] with M hM
  apply ENNReal.ofReal_le_ofReal
  have ha : (0 : ℝ) < (10 : ℝ) ^ 17 := by positivity
  exact inv_anti₀ ha hM.1

lemma massMoment_nonneg (w : World) : 0 ≤ massMoment w := by
  unfold massMoment
  exact ENNReal.toReal_nonneg

lemma numberDensity_nonneg (w : World) : 0 ≤ numberDensity w := by
  unfold numberDensity
  exact ENNReal.toReal_nonneg

lemma pbh_comb (w : World) (h : Hypothesis w) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ M, ENNReal.ofReal (M + p * M⁻¹) ∂w.pbh
      = ENNReal.ofReal (massMoment w + p * numberDensity w) := by
  have hae : (fun M : ℝ => ENNReal.ofReal (M + p * M⁻¹)) =ᵐ[w.pbh]
      fun M => ENNReal.ofReal M + ENNReal.ofReal p * ENNReal.ofReal M⁻¹ := by
    filter_upwards [ae_window w h] with M hM
    have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM.1
    rw [ENNReal.ofReal_add hMpos.le (mul_nonneg hp (inv_nonneg.mpr hMpos.le)),
      ENNReal.ofReal_mul hp]
  have hm : Measurable (fun M : ℝ => ENNReal.ofReal M) := ENNReal.measurable_ofReal
  rw [lintegral_congr_ae hae, lintegral_add_left hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hx : 0 ≤ massMoment w := massMoment_nonneg w
  have hn : 0 ≤ numberDensity w := numberDensity_nonneg w
  rw [ENNReal.ofReal_add hx (mul_nonneg hp hn), ENNReal.ofReal_mul hp]
  unfold massMoment numberDensity
  rw [ENNReal.ofReal_toReal (X_ne_top w h), ENNReal.ofReal_toReal (N_ne_top w h)]

lemma kant_point {a b M : ℝ} (ha : 0 < a) (hab : a ≤ M ∧ M ≤ b) :
    M + a * b * M⁻¹ ≤ a + b := by
  have hM : 0 < M := lt_of_lt_of_le ha hab.1
  have hM0 : M ≠ 0 := hM.ne'
  have key : M * M + a * b ≤ (a + b) * M := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab.1) (sub_nonneg.2 hab.2)]
  have e : (M + a * b * M⁻¹) * M = M * M + a * b := by
    calc (M + a * b * M⁻¹) * M = M * M + a * b * (M⁻¹ * M) := by ring
      _ = M * M + a * b := by rw [inv_mul_cancel₀ hM0, mul_one]
  have h2 : (M + a * b * M⁻¹) * M ≤ (a + b) * M := by rw [e]; exact key
  exact le_of_mul_le_mul_right h2 hM

lemma cs_point {t M : ℝ} (hM : 0 < M) : 2 * t ≤ M + t ^ 2 * M⁻¹ := by
  have hM0 : M ≠ 0 := hM.ne'
  have e : (M + t ^ 2 * M⁻¹) * M = M * M + t ^ 2 := by
    calc (M + t ^ 2 * M⁻¹) * M = M * M + t ^ 2 * (M⁻¹ * M) := by ring
      _ = M * M + t ^ 2 := by rw [inv_mul_cancel₀ hM0, mul_one]
  have h2 : 2 * t * M ≤ (M + t ^ 2 * M⁻¹) * M := by
    rw [e]; nlinarith [sq_nonneg (M - t)]
  exact le_of_mul_le_mul_right h2 hM

lemma pbh_upper (w : World) (h : Hypothesis w) :
    massMoment w + (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 * numberDensity w
      ≤ ((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) * w.ρDM := by
  have hp : (0 : ℝ) ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 := by positivity
  have hab0 : (0 : ℝ) ≤ (10 : ℝ) ^ 17 + (10 : ℝ) ^ 23 := by positivity
  have hle : ∫⁻ M, ENNReal.ofReal (M + (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 * M⁻¹) ∂w.pbh
      ≤ ∫⁻ _M, ENNReal.ofReal ((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) ∂w.pbh := by
    apply lintegral_mono_ae
    filter_upwards [ae_window w h] with M hM
    exact ENNReal.ofReal_le_ofReal (kant_point (by positivity) hM)
  rw [pbh_comb w h hp, lintegral_const, univ_eq w h,
    ← ENNReal.ofReal_mul hab0] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hab0 w.ρDM_pos.le)).mp hle

lemma pbh_lower (w : World) (h : Hypothesis w) (t : ℝ) :
    2 * t * w.ρDM ≤ massMoment w + t ^ 2 * numberDensity w := by
  have hp : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hx : 0 ≤ massMoment w := massMoment_nonneg w
  have hn : 0 ≤ numberDensity w := numberDensity_nonneg w
  by_cases ht : t ≤ 0
  · nlinarith [mul_nonneg hp hn, w.ρDM_pos, ht]
  have ht' : 0 < t := not_le.mp ht
  have ht2 : (0 : ℝ) ≤ 2 * t := by linarith
  have hle : ∫⁻ _M, ENNReal.ofReal (2 * t) ∂w.pbh
      ≤ ∫⁻ M, ENNReal.ofReal (M + t ^ 2 * M⁻¹) ∂w.pbh := by
    apply lintegral_mono_ae
    filter_upwards [ae_window w h] with M hM
    exact ENNReal.ofReal_le_ofReal (cs_point (lt_of_lt_of_le (by positivity) hM.1))
  rw [pbh_comb w h hp, lintegral_const, univ_eq w h,
    ← ENNReal.ofReal_mul ht2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx (mul_nonneg hp hn))).mp hle

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hρ : 0 < w.ρDM := w.ρDM_pos
  have hx : 0 ≤ massMoment w := massMoment_nonneg w
  have hn : 0 ≤ numberDensity w := numberDensity_nonneg w
  have hU := pbh_upper w h
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hn with h0 | hpos
    · exfalso
      have h2 : (2 * w.ρDM) ≠ 0 := (mul_pos two_pos hρ).ne'
      have hl := pbh_lower w h ((massMoment w + 1) * (2 * w.ρDM)⁻¹)
      have e : 2 * ((massMoment w + 1) * (2 * w.ρDM)⁻¹) * w.ρDM = massMoment w + 1 := by
        calc 2 * ((massMoment w + 1) * (2 * w.ρDM)⁻¹) * w.ρDM
            = (massMoment w + 1) * ((2 * w.ρDM) * (2 * w.ρDM)⁻¹) := by ring
          _ = massMoment w + 1 := by rw [mul_inv_cancel₀ h2, mul_one]
      rw [e, ← h0, mul_zero, add_zero] at hl
      linarith
    · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = w.ρDM * (numberDensity w)⁻¹ := ⟨_, rfl⟩
      have htn : t * numberDensity w = w.ρDM := by
        rw [ht]
        calc w.ρDM * (numberDensity w)⁻¹ * numberDensity w
            = w.ρDM * ((numberDensity w)⁻¹ * numberDensity w) := by ring
          _ = w.ρDM := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
      have hl := pbh_lower w h t
      have h1 : t ^ 2 * numberDensity w ≤ massMoment w := by
        have e : 2 * t * w.ρDM = 2 * (t ^ 2 * numberDensity w) := by
          rw [← htn]; ring
        linarith
      have e2 : w.ρDM ^ 2 = t ^ 2 * numberDensity w * numberDensity w := by
        rw [← htn]; ring
      rw [e2]
      nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]
  · have h4 : (0 : ℝ) < 4 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h4]
    have hs : 0 ≤ massMoment w + (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 * numberDensity w := by
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23) hn
      linarith
    have hsq := mul_self_le_mul_self hs hU
    nlinarith [hsq, sq_nonneg (massMoment w - (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23 * numberDensity w)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyWorld, ?_⟩
  rintro ⟨h1, -⟩
  have hn : numberDensity emptyWorld = 0 := by
    show (∫⁻ M, ENNReal.ofReal M⁻¹ ∂(0 : Measure ℝ)).toReal = 0
    simp
  have hx : massMoment emptyWorld = 0 := by
    show (∫⁻ M, ENNReal.ofReal M ∂(0 : Measure ℝ)).toReal = 0
    simp
  have hρ : emptyWorld.ρDM = 1 := rfl
  rw [hn, hx, hρ] at h1
  norm_num at h1
