-- @@ Hyp
/-!
Dimensional reduction near the Planck scale (Carlip, arXiv:1705.05417).

"Effective dimension" here means the spectral dimension, which is the
measure Carlip and most of this literature use. Let a test particle diffuse
on spacetime for a diffusion time `σ`, and let `P σ` be the probability that
it has returned to its starting point (the heat-kernel trace). The spectral
dimension is

  d_S(σ) = -2 · d log P / d log σ = -2 σ P'(σ) / P(σ).

On flat `n`-dimensional space `P σ ∝ σ^(-n/2)`, so `d_S = n`. Small `σ`
probes short distances (`σ ≪ ℓ_Planck²`). Large `σ` probes long distances.

The model only assumes the following:
* `P` is a positive, differentiable return probability on diffusion times `σ > 0`;
* at long distances spacetime looks classical and four-dimensional (`d_S → 4` as `σ → ∞`).

The hypothesis, which is not built into `World`, says that the effective
dimension falls to two at short distances: `d_S(σ) → 2` as `σ → 0⁺`.
-/

/-- Spectral dimension from a return probability `P` and its derivative `P'`:
`d_S(σ) = -2 σ P'(σ) / P(σ)`. -/
def specDimOf (P P' : ℝ → ℝ) (σ : ℝ) : ℝ := -2 * σ * P' σ / P σ

/-- A spacetime, described by its diffusion return probability. -/
structure World : Type where
  /-- return probability `P σ` of a random walker after diffusion time `σ` -/
  P : ℝ → ℝ
  /-- its derivative in `σ` -/
  P' : ℝ → ℝ
  /-- return probabilities are positive -/
  P_pos : ∀ σ : ℝ, 0 < σ → 0 < P σ
  /-- `P'` really is the derivative of `P` -/
  P_deriv : ∀ σ : ℝ, 0 < σ → HasDerivAt P (P' σ) σ
  /-- modelling assumption: at long distances spacetime is classical and 4-dimensional -/
  ir_four : Filter.Tendsto (specDimOf P P') Filter.atTop (nhds 4)

/-- The spectral (effective) dimension at diffusion scale `σ`. -/
def specDim (w : World) : ℝ → ℝ := specDimOf w.P w.P'

/-- The claim: near the Planck length (diffusion time `σ → 0⁺`) the effective
dimension of spacetime falls from 4 to 2 (one space and one time dimension). -/
def Hypothesis (w : World) : Prop :=
  Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)

/-! ### A world with dimensional reduction: `P σ = 1/(σ(1+σ))`, `d_S = 4 - 2/(1+σ)`. -/

def P1 (σ : ℝ) : ℝ := (σ * (1 + σ))⁻¹
def P1' (σ : ℝ) : ℝ := -(1 * (1 + σ) + σ * 1) / (σ * (1 + σ)) ^ 2

lemma P1_eq (σ : ℝ) (hσ : 0 < σ) : specDimOf P1 P1' σ = 4 - 2 / (1 + σ) := by
  have h1 : (1 + σ) ≠ 0 := (by linarith : (0:ℝ) < 1 + σ).ne'
  have h2 : σ ≠ 0 := hσ.ne'
  unfold specDimOf P1 P1'
  first
    | (field_simp; ring)
    | field_simp

lemma P1_deriv (σ : ℝ) (hσ : 0 < σ) : HasDerivAt P1 (P1' σ) σ := by
  have hne : σ * (1 + σ) ≠ 0 := (mul_pos hσ (by linarith)).ne'
  have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have h2 : HasDerivAt (fun y : ℝ => y * (1 + y)) (1 * (1 + σ) + σ * 1) σ :=
    h1.mul (h1.const_add 1)
  have h3 : HasDerivAt (fun y : ℝ => (y * (1 + y))⁻¹)
      (-(1 * (1 + σ) + σ * 1) / (σ * (1 + σ)) ^ 2) σ := h2.inv hne
  exact h3

def w1 : World where
  P := P1
  P' := P1'
  P_pos := fun σ hσ => inv_pos.mpr (mul_pos hσ (by linarith))
  P_deriv := P1_deriv
  ir_four := by
    have hg : Filter.Tendsto (fun σ : ℝ => 1 + σ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := fun σ : ℝ => σ)
        (fun σ => le_add_of_nonneg_left zero_le_one) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun σ : ℝ => 2 / (1 + σ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hg
    have h3 : Filter.Tendsto (fun σ : ℝ => 4 - 2 / (1 + σ)) Filter.atTop (nhds (4 - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    exact h3.congr' ((Filter.eventually_gt_atTop 0).mono fun σ hσ => (P1_eq σ hσ).symm)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨w1, ?_⟩
  unfold Hypothesis specDim
  have hc : ContinuousAt (fun σ : ℝ => 4 - 2 / (1 + σ)) 0 :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by norm_num : (1:ℝ) + 0 ≠ 0))
  have h0 : Filter.Tendsto (fun σ : ℝ => 4 - 2 / (1 + σ)) (nhds 0) (nhds 2) := by
    convert hc.tendsto using 2
    norm_num
  exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr'
    (eventually_mem_nhdsWithin.mono fun σ hσ => (P1_eq σ hσ).symm)

/-! ### A world that stays 4-dimensional: `P σ = 1/σ²`, `d_S ≡ 4`. -/

def P2 (σ : ℝ) : ℝ := (σ * σ)⁻¹
def P2' (σ : ℝ) : ℝ := -(1 * σ + σ * 1) / (σ * σ) ^ 2

lemma P2_eq (σ : ℝ) (hσ : 0 < σ) : specDimOf P2 P2' σ = 4 := by
  have h2 : σ ≠ 0 := hσ.ne'
  unfold specDimOf P2 P2'
  first
    | (field_simp; ring)
    | field_simp

lemma P2_deriv (σ : ℝ) (hσ : 0 < σ) : HasDerivAt P2 (P2' σ) σ := by
  have hne : σ * σ ≠ 0 := (mul_pos hσ hσ).ne'
  have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have h2 : HasDerivAt (fun y : ℝ => y * y) (1 * σ + σ * 1) σ := h1.mul h1
  have h3 : HasDerivAt (fun y : ℝ => (y * y)⁻¹) (-(1 * σ + σ * 1) / (σ * σ) ^ 2) σ :=
    h2.inv hne
  exact h3

def w2 : World where
  P := P2
  P' := P2'
  P_pos := fun σ hσ => inv_pos.mpr (mul_pos hσ hσ)
  P_deriv := P2_deriv
  ir_four := tendsto_const_nhds.congr'
    ((Filter.eventually_gt_atTop 0).mono fun σ hσ => (P2_eq σ hσ).symm)

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Hypothesis specDim at h
  have h4 : Filter.Tendsto (specDimOf w2.P w2.P') (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => (P2_eq σ hσ).symm)
  have := tendsto_nhds_unique h h4
  norm_num at this

-- @@ Stmt
/-- Short-distance return probability obeys the 2D law `P ~ 1/σ` up to arbitrarily
small power corrections: bounded above by `C σ^(-a)` for every `a > 1` and below by
`c σ^(-a)` (with `c > 0`) for every `a < 1`, for all small diffusion times. -/
def Result (w : World) : Prop :=
  (∀ a : ℝ, 1 < a → ∃ δ > 0, ∃ C : ℝ, ∀ σ ∈ Set.Ioo 0 δ, σ ^ a * w.P σ ≤ C) ∧
  (∀ a : ℝ, a < 1 → ∃ δ > 0, ∃ c > 0, ∀ σ ∈ Set.Ioo 0 δ, c ≤ σ ^ a * w.P σ)

-- @@ Proof
lemma hasDeriv_f (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => x ^ a * w.P x)
      (a * σ ^ (a - 1) * w.P σ + σ ^ a * w.P' σ) σ :=
  (Real.hasDerivAt_rpow_const (Or.inl hσ.ne')).mul (w.P_deriv σ hσ)

lemma deriv_eq (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    a * σ ^ (a - 1) * w.P σ + σ ^ a * w.P' σ
      = σ ^ (a - 1) * (a * w.P σ + σ * w.P' σ) := by
  have hs : σ ^ a = σ ^ (a - 1) * σ := by
    rw [← Real.rpow_add_one hσ.ne' (a - 1), sub_add_cancel]
  rw [hs]
  ring

lemma deriv_pos (w : World) (a σ : ℝ) (hσ : 0 < σ) (h : specDim w σ < 2 * a) :
    0 < a * σ ^ (a - 1) * w.P σ + σ ^ a * w.P' σ := by
  rw [deriv_eq w a σ hσ]
  have hP := w.P_pos σ hσ
  have h' : -2 * σ * w.P' σ / w.P σ < 2 * a := h
  rw [div_lt_iff₀ hP] at h'
  have hq : 0 < a * w.P σ + σ * w.P' σ := by nlinarith
  exact mul_pos (Real.rpow_pos_of_pos hσ _) hq

lemma deriv_neg (w : World) (a σ : ℝ) (hσ : 0 < σ) (h : 2 * a < specDim w σ) :
    a * σ ^ (a - 1) * w.P σ + σ ^ a * w.P' σ < 0 := by
  rw [deriv_eq w a σ hσ]
  have hP := w.P_pos σ hσ
  have h' : 2 * a < -2 * σ * w.P' σ / w.P σ := h
  rw [lt_div_iff₀ hP] at h'
  have hq : a * w.P σ + σ * w.P' σ < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hσ _) hq

lemma mono_of (w : World) (a u : ℝ) (h : ∀ σ ∈ Set.Ioo 0 u, specDim w σ < 2 * a) :
    MonotoneOn (fun x : ℝ => x ^ a * w.P x) (Set.Ioo 0 u) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 u) ?_ ?_ ?_
  · intro x hx
    exact (hasDeriv_f w a x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (hasDeriv_f w a x hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDeriv_f w a x hx.1).deriv]
    exact (deriv_pos w a x hx.1 (h x hx)).le

lemma anti_of (w : World) (a u : ℝ) (h : ∀ σ ∈ Set.Ioo 0 u, 2 * a < specDim w σ) :
    AntitoneOn (fun x : ℝ => x ^ a * w.P x) (Set.Ioo 0 u) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 u) ?_ ?_ ?_
  · intro x hx
    exact (hasDeriv_f w a x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (hasDeriv_f w a x hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDeriv_f w a x hx.1).deriv]
    exact (deriv_neg w a x hx.1 (h x hx)).le

lemma eventually_lt (w : World) (h : Hypothesis w) (b : ℝ) (hb : 2 < b) :
    ∃ u > 0, ∀ σ ∈ Set.Ioo 0 u, specDim w σ < b := by
  have hev : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), specDim w σ < b :=
    h.eventually (gt_mem_nhds hb)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  exact ⟨u, hu, fun σ hσ => hsub hσ⟩

lemma eventually_gt (w : World) (h : Hypothesis w) (b : ℝ) (hb : b < 2) :
    ∃ u > 0, ∀ σ ∈ Set.Ioo 0 u, b < specDim w σ := by
  have hev : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), b < specDim w σ :=
    h.eventually (lt_mem_nhds hb)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  exact ⟨u, hu, fun σ hσ => hsub hσ⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  constructor
  · intro a ha
    obtain ⟨u, hu, hlt⟩ := eventually_lt w h (2 * a) (by linarith)
    have hm := mono_of w a u hlt
    refine ⟨u / 2, by linarith, (u / 2) ^ a * w.P (u / 2), fun σ hσ => ?_⟩
    have h1 : 0 < σ := hσ.1
    have h2 : σ < u / 2 := hσ.2
    exact hm ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ h2.le
  · intro a ha
    obtain ⟨u, hu, hgt⟩ := eventually_gt w h (2 * a) (by linarith)
    have hm := anti_of w a u hgt
    refine ⟨u / 2, by linarith, (u / 2) ^ a * w.P (u / 2),
      mul_pos (Real.rpow_pos_of_pos (by linarith) a) (w.P_pos _ (by linarith)),
      fun σ hσ => ?_⟩
    have h1 : 0 < σ := hσ.1
    have h2 : σ < u / 2 := hσ.2
    exact hm ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ h2.le

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun hR => ?_⟩
  obtain ⟨δ, hδ, C, H⟩ := hR.1 ((3:ℝ) / 2) (by norm_num)
  have hδ' : (0:ℝ) < δ := hδ
  have hTδ : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ'.ne'
  have hdi : 0 < δ⁻¹ := inv_pos.mpr hδ'
  have habs : C ≤ |C| := le_abs_self C
  have habs0 : 0 ≤ |C| := abs_nonneg C
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |C| + 1 + δ⁻¹ := ⟨_, rfl⟩
  have hT1 : 1 < T := by rw [hT]; linarith
  have hTpos : 0 < T := by linarith
  have hδT : δ⁻¹ < T := by rw [hT]; linarith
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T⁻¹ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact inv_pos.mpr hTpos
  have hsT : s * T = 1 := by rw [hs_def]; exact inv_mul_cancel₀ hTpos.ne'
  have hs1 : s < 1 := by
    have k := mul_lt_mul_of_pos_left hT1 hs
    linarith
  have hsδ : s < δ := by
    have k := mul_lt_mul_of_pos_left hδT hs
    have k2 : s * δ⁻¹ < 1 := by linarith
    have e : s = s * δ⁻¹ * δ := by rw [mul_assoc, hTδ, mul_one]
    calc s = s * δ⁻¹ * δ := e
      _ < 1 * δ := mul_lt_mul_of_pos_right k2 hδ'
      _ = δ := one_mul δ
  have hs2δ : s ^ 2 < δ := by nlinarith
  have H' : (s ^ 2) ^ ((3:ℝ) / 2) * P2 (s ^ 2) ≤ C := H (s ^ 2) ⟨by positivity, hs2δ⟩
  have hpow : (s ^ 2 : ℝ) ^ ((3:ℝ) / 2) = s ^ 3 := by
    rw [show (s ^ 2 : ℝ) = s ^ ((2:ℕ):ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul hs.le]
    rw [show ((2:ℕ):ℝ) * ((3:ℝ) / 2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow] at H'
  unfold P2 at H'
  have hs0 : s ≠ 0 := hs.ne'
  have e : s ^ 3 * (s ^ 2 * s ^ 2)⁻¹ = s⁻¹ := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e, hs_def, inv_inv] at H'
  rw [hT] at H'
  linarith
