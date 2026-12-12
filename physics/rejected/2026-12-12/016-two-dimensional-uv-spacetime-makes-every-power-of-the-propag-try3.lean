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
/-- UV finiteness of all propagator powers beyond the first: for every `a > 0`
the diffusion integral `∫₀¹ σ^a P(σ) dσ` converges. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, 0 < a →
    MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Ioc 0 1)

-- @@ Proof
lemma f_cont (w : World) (a : ℝ) :
    ContinuousOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Ioi 0) := by
  intro x hx
  have hx' : (0:ℝ) < x := hx
  have h1 : ContinuousAt (fun σ : ℝ => σ ^ a) x :=
    (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx'.ne')).continuousAt
  exact (h1.mul (w.P_deriv x hx').continuousAt).continuousWithinAt

lemma uv_bound (w : World) (h : Hypothesis w) (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ K : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ b →
      σ ^ a * w.P σ ≤ K * σ ^ (a / 2 - 1) := by
  unfold Hypothesis at h
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hδ'⟩ := h a ha
  have hP' : ∀ σ : ℝ, 0 < σ → σ < δ →
      0 < (1 + a / 2) * w.P σ + σ * w.P' σ := by
    intro σ hσ hσδ
    have hd : dist σ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ]; exact hσδ
    have hb := hδ' (show σ ∈ Set.Ioi (0:ℝ) from hσ) hd
    rw [Real.dist_eq] at hb
    have hlt0 : specDim w σ < 2 + a := by
      have := (abs_lt.mp hb).2
      linarith
    have hP := w.P_pos σ hσ
    have hlt : -2 * σ * w.P' σ / w.P σ < 2 + a := hlt0
    have hlt2 : -2 * σ * w.P' σ < (2 + a) * w.P σ := (div_lt_iff₀ hP).mp hlt
    have e : (1 + a / 2) * w.P σ + σ * w.P' σ
        = ((2 + a) * w.P σ - (-2 * σ * w.P' σ)) / 2 := by ring
    rw [e]
    exact div_pos (sub_pos.mpr hlt2) two_pos
  have hg : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y ^ (1 + a / 2) * w.P y)
      ((1 + a / 2) * x ^ (1 + a / 2 - 1) * w.P x + x ^ (1 + a / 2) * w.P' x) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (p := 1 + a / 2) (Or.inl hx.ne')).mul (w.P_deriv x hx)
  have hg_nonneg : ∀ x : ℝ, 0 < x → x < δ →
      0 ≤ (1 + a / 2) * x ^ (1 + a / 2 - 1) * w.P x + x ^ (1 + a / 2) * w.P' x := by
    intro x hx hxδ
    have hs : 0 < x ^ (1 + a / 2) := Real.rpow_pos_of_pos hx _
    have e1 : x ^ (1 + a / 2 - 1) = x ^ (1 + a / 2) / x := Real.rpow_sub_one hx.ne' _
    have e2 : x ^ (1 + a / 2) / x * x = x ^ (1 + a / 2) := div_mul_cancel₀ _ hx.ne'
    rw [e1]
    have e3 : (1 + a / 2) * (x ^ (1 + a / 2) / x) * w.P x + x ^ (1 + a / 2) * w.P' x
        = (x ^ (1 + a / 2) / x) * ((1 + a / 2) * w.P x + x * w.P' x) := by
      calc (1 + a / 2) * (x ^ (1 + a / 2) / x) * w.P x + x ^ (1 + a / 2) * w.P' x
          = (1 + a / 2) * (x ^ (1 + a / 2) / x) * w.P x
              + (x ^ (1 + a / 2) / x * x) * w.P' x := by rw [e2]
        _ = (x ^ (1 + a / 2) / x) * ((1 + a / 2) * w.P x + x * w.P' x) := by ring
    rw [e3]
    exact (mul_pos (div_pos hs hx) (hP' x hx hxδ)).le
  have hmono : MonotoneOn (fun y : ℝ => y ^ (1 + a / 2) * w.P y) (Set.Ioo 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
    · intro x hx
      exact (hg x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      exact (hg x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hg x hx.1).deriv]
      exact hg_nonneg x hx.1 hx.2
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = min (δ / 2) 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb_def]; exact lt_min (by linarith) one_pos
  have hb1 : b ≤ 1 := by rw [hb_def]; exact min_le_right _ _
  have hbδ : b < δ := by
    rw [hb_def]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨b, hb0, hb1, b ^ (1 + a / 2) * w.P b, ?_⟩
  intro σ hσ hσb
  have hle : σ ^ (1 + a / 2) * w.P σ ≤ b ^ (1 + a / 2) * w.P b :=
    hmono ⟨hσ, lt_of_le_of_lt hσb hbδ⟩ ⟨hb0, hbδ⟩ hσb
  have hsplit : σ ^ a = σ ^ (a / 2 - 1) * σ ^ (1 + a / 2) := by
    rw [← Real.rpow_add hσ]
    congr 1; ring
  have hnn : 0 ≤ σ ^ (a / 2 - 1) := Real.rpow_nonneg hσ.le _
  calc σ ^ a * w.P σ = σ ^ (a / 2 - 1) * (σ ^ (1 + a / 2) * w.P σ) := by
        rw [hsplit]; ring
    _ ≤ σ ^ (a / 2 - 1) * (b ^ (1 + a / 2) * w.P b) :=
        mul_le_mul_of_nonneg_left hle hnn
    _ = b ^ (1 + a / 2) * w.P b * σ ^ (a / 2 - 1) := mul_comm _ _

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h a ha
  obtain ⟨b, hb0, hb1, K, hK⟩ := uv_bound w h a ha
  have hcont := f_cont w a
  have hsub1 : Set.Ioc (0:ℝ) b ⊆ Set.Ioi (0:ℝ) := by
    intro x hx
    exact (hx.1 : (0:ℝ) < x)
  have hsub2 : Set.Icc b (1:ℝ) ⊆ Set.Ioi (0:ℝ) := by
    intro x hx
    exact (lt_of_lt_of_le hb0 hx.1 : (0:ℝ) < x)
  have hnear : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Ioc 0 b) := by
    have hr : IntervalIntegrable (fun σ : ℝ => σ ^ (a / 2 - 1)) MeasureTheory.volume 0 b := by
      first
      | exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      | exact intervalIntegrable_rpow' (by linarith)
    have hr' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le).mp hr
    have hdom : MeasureTheory.Integrable (fun σ : ℝ => K * σ ^ (a / 2 - 1))
        (MeasureTheory.volume.restrict (Set.Ioc 0 b)) :=
      MeasureTheory.Integrable.const_mul hr' K
    show MeasureTheory.Integrable (fun σ : ℝ => σ ^ a * w.P σ)
      (MeasureTheory.volume.restrict (Set.Ioc 0 b))
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · exact (hcont.mono hsub1).aestronglyMeasurable measurableSet_Ioc
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun σ hσ => ?_)
      have hσ0 : 0 < σ := hσ.1
      have hra : 0 ≤ σ ^ a := Real.rpow_nonneg hσ0.le _
      have hnn : 0 ≤ σ ^ a * w.P σ := mul_nonneg hra (w.P_pos σ hσ0).le
      show ‖σ ^ a * w.P σ‖ ≤ K * σ ^ (a / 2 - 1)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hK σ hσ0 hσ.2
  have hfar : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Ioc b 1) := by
    have hI : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Icc b 1) :=
      (hcont.mono hsub2).integrableOn_Icc
    exact hI.mono_set Set.Ioc_subset_Icc_self
  rw [← Set.Ioc_union_Ioc_eq_Ioc hb0.le hb1]
  exact hnear.union hfar

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h1 := h 1 one_pos
  have heq : Set.EqOn (fun σ : ℝ => σ ^ (1:ℝ) * w2.P σ) (fun σ : ℝ => σ⁻¹)
      (Set.Ioc 0 1) := by
    intro σ hσ
    have hne : σ ≠ 0 := (hσ.1 : (0:ℝ) < σ).ne'
    show σ ^ (1:ℝ) * (σ * σ)⁻¹ = σ⁻¹
    rw [Real.rpow_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have h2 : MeasureTheory.IntegrableOn (fun σ : ℝ => σ⁻¹) (Set.Ioc 0 1) :=
    h1.congr_fun heq measurableSet_Ioc
  have h3 : IntervalIntegrable (fun σ : ℝ => σ⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2
  have h4 : (0:ℝ) = 1 ∨ (0:ℝ) ∉ Set.uIcc (0:ℝ) 1 := intervalIntegrable_inv_iff.mp h3
  rcases h4 with h4 | h4
  · norm_num at h4
  · exact h4 Set.left_mem_uIcc
