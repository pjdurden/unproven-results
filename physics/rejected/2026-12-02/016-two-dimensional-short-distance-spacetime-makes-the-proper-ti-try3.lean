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
/-- The proper-time weighted return probability `σ^a · P(σ)`, the integrand of
the coincident-point propagator with a power-law proper-time weight. -/
def weighted (w : World) (a σ : ℝ) : ℝ := σ ^ a * w.P σ

/-- The short-distance (UV) divergence of `∫ P(σ) dσ` is exactly marginal:
any positive power of proper time makes it finite on `(0,1)`, any negative
power keeps it infinite. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, (0 < a → MeasureTheory.IntegrableOn (weighted w a) (Set.Ioo 0 1)) ∧
    (a < 0 → ¬ MeasureTheory.IntegrableOn (weighted w a) (Set.Ioo 0 1))

-- @@ Proof
open MeasureTheory

lemma rpow_Ioo_iff {s t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => x ^ s) (Set.Ioo 0 t) ↔ -1 < s := by
  first
    | exact intervalIntegral.integrableOn_Ioo_rpow_iff ht
    | exact integrableOn_Ioo_rpow_iff ht
    | exact Real.integrableOn_Ioo_rpow_iff ht
    | exact MeasureTheory.integrableOn_Ioo_rpow_iff ht

lemma sd_mul (w : World) (σ : ℝ) (hσ : 0 < σ) :
    specDim w σ * w.P σ = -2 * σ * w.P' σ := by
  unfold specDim specDimOf
  exact div_mul_cancel₀ _ (w.P_pos σ hσ).ne'

lemma hderiv (w : World) (b σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun x => x ^ b * w.P x)
      (σ ^ (b - 1) * (w.P σ * (2 * b - specDim w σ) / 2)) σ := by
  have h1 := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hσ.ne')).mul (w.P_deriv σ hσ)
  convert h1 using 1
  have hq : σ ^ b = σ ^ (b - 1) * σ := by
    have := Real.rpow_add hσ (b - 1) 1
    rw [sub_add_cancel, Real.rpow_one] at this
    exact this
  have hS := sd_mul w σ hσ
  rw [hq]
  linear_combination (-(σ ^ (b - 1)) / 2) * hS

lemma upper (w : World) (b s0 : ℝ)
    (hd : ∀ σ, 0 < σ → σ < s0 → specDim w σ < 2 * b) :
    ∀ σ, 0 < σ → σ ≤ s0 → σ ^ b * w.P σ ≤ s0 ^ b * w.P s0 := by
  intro σ hσ hle
  rcases hle.lt_or_eq with hlt | heq
  · have hcont : ContinuousOn (fun x => x ^ b * w.P x) (Set.Icc σ s0) :=
      fun x hx => (hderiv w b x (hσ.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun x => x ^ b * w.P x)
      (fun x => x ^ (b - 1) * (w.P x * (2 * b - specDim w x) / 2)) hlt hcont
      (fun x hx => hderiv w b x (hσ.trans hx.1))
    have hc0 : 0 < c := hσ.trans hc.1
    have hpos : 0 ≤ c ^ (b - 1) * (w.P c * (2 * b - specDim w c) / 2) :=
      mul_nonneg (Real.rpow_nonneg hc0.le _)
        (div_nonneg (mul_nonneg (w.P_pos c hc0).le
          (sub_nonneg.2 (hd c hc0 hc.2).le)) zero_le_two)
    have hsub : 0 < s0 - σ := sub_pos.2 hlt
    have key : c ^ (b - 1) * (w.P c * (2 * b - specDim w c) / 2) * (s0 - σ)
        = s0 ^ b * w.P s0 - σ ^ b * w.P σ := (eq_div_iff hsub.ne').mp hcd
    have hprod : 0 ≤ c ^ (b - 1) * (w.P c * (2 * b - specDim w c) / 2) * (s0 - σ) :=
      mul_nonneg hpos hsub.le
    linarith
  · rw [heq]

lemma lower (w : World) (b s0 : ℝ)
    (hd : ∀ σ, 0 < σ → σ < s0 → 2 * b < specDim w σ) :
    ∀ σ, 0 < σ → σ ≤ s0 → s0 ^ b * w.P s0 ≤ σ ^ b * w.P σ := by
  intro σ hσ hle
  rcases hle.lt_or_eq with hlt | heq
  · have hcont : ContinuousOn (fun x => x ^ b * w.P x) (Set.Icc σ s0) :=
      fun x hx => (hderiv w b x (hσ.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun x => x ^ b * w.P x)
      (fun x => x ^ (b - 1) * (w.P x * (2 * b - specDim w x) / 2)) hlt hcont
      (fun x hx => hderiv w b x (hσ.trans hx.1))
    have hc0 : 0 < c := hσ.trans hc.1
    have hE : 0 ≤ c ^ (b - 1) * (w.P c * (specDim w c - 2 * b) / 2) :=
      mul_nonneg (Real.rpow_nonneg hc0.le _)
        (div_nonneg (mul_nonneg (w.P_pos c hc0).le
          (sub_nonneg.2 (hd c hc0 hc.2).le)) zero_le_two)
    have hsub : 0 < s0 - σ := sub_pos.2 hlt
    have key : c ^ (b - 1) * (w.P c * (2 * b - specDim w c) / 2) * (s0 - σ)
        = s0 ^ b * w.P s0 - σ ^ b * w.P σ := (eq_div_iff hsub.ne').mp hcd
    have hprod : 0 ≤ c ^ (b - 1) * (w.P c * (specDim w c - 2 * b) / 2) * (s0 - σ) :=
      mul_nonneg hE hsub.le
    have hDE : c ^ (b - 1) * (w.P c * (2 * b - specDim w c) / 2) * (s0 - σ)
        = -(c ^ (b - 1) * (w.P c * (specDim w c - 2 * b) / 2) * (s0 - σ)) := by ring
    linarith
  · rw [heq]

lemma wcont (w : World) (a : ℝ) : ContinuousOn (weighted w a) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx'.ne')).continuousAt.mul
    (w.P_deriv x hx').continuousAt).continuousWithinAt

lemma near (w : World) (h : Hypothesis w) (ε : ℝ) (hε : 0 < ε) :
    ∃ s0, 0 < s0 ∧ s0 ≤ 1 ∧ ∀ σ, 0 < σ → σ < s0 → |specDim w σ - 2| < ε := by
  unfold Hypothesis at h
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun σ hσ hlt => ?_⟩
  have h1 : σ ∈ Set.Ioi (0:ℝ) := hσ
  have h2 : dist σ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    linarith [min_le_left (δ / 2) 1]
  have := hball h1 h2
  rwa [Real.dist_eq] at this

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  intro a
  constructor
  · intro ha
    obtain ⟨s0, hs0, hs1, hnear⟩ := near w h a ha
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 + a / 2 := ⟨_, rfl⟩
    have hup := upper w b s0 (fun σ hσ hlt => by
      obtain ⟨h1, h2⟩ := abs_lt.mp (hnear σ hσ hlt)
      linarith)
    have hexp : -1 < a - b := by rw [hb]; linarith
    have hr : IntegrableOn (fun σ : ℝ => σ ^ (a - b)) (Set.Ioo 0 s0) :=
      (rpow_Ioo_iff hs0).mpr hexp
    have hg : IntegrableOn (fun σ : ℝ => (s0 ^ b * w.P s0) * σ ^ (a - b)) (Set.Ioo 0 s0) :=
      Integrable.const_mul hr (s0 ^ b * w.P s0)
    have hI1 : IntegrableOn (weighted w a) (Set.Ioo 0 s0) := by
      refine Integrable.mono' hg
        (((wcont w a).mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun σ hσ => ?_)
      have hσ0 : 0 < σ := hσ.1
      have hsplit : σ ^ a = σ ^ (a - b) * σ ^ b := by
        rw [← Real.rpow_add hσ0, sub_add_cancel]
      have hnn : 0 ≤ weighted w a σ :=
        mul_nonneg (Real.rpow_nonneg hσ0.le _) (w.P_pos σ hσ0).le
      rw [Real.norm_of_nonneg hnn]
      show σ ^ a * w.P σ ≤ s0 ^ b * w.P s0 * σ ^ (a - b)
      rw [hsplit, mul_assoc]
      have hle := hup σ hσ0 hσ.2.le
      have hpow : 0 ≤ σ ^ (a - b) := Real.rpow_nonneg hσ0.le _
      calc σ ^ (a - b) * (σ ^ b * w.P σ) ≤ σ ^ (a - b) * (s0 ^ b * w.P s0) :=
            mul_le_mul_of_nonneg_left hle hpow
        _ = s0 ^ b * w.P s0 * σ ^ (a - b) := by ring
    have hsubI : Set.Icc s0 1 ⊆ Set.Ioi (0:ℝ) := by
      intro x hx
      exact (lt_of_lt_of_le hs0 hx.1 : (0:ℝ) < x)
    have hI2 : IntegrableOn (weighted w a) (Set.Icc s0 1) :=
      ((wcont w a).mono hsubI).integrableOn_Icc
    have hcover : Set.Ioo (0:ℝ) 1 ⊆ Set.Ioo 0 s0 ∪ Set.Icc s0 1 := by
      intro x hx
      rcases lt_or_ge x s0 with hxs | hxs
      · exact Or.inl ⟨hx.1, hxs⟩
      · exact Or.inr ⟨hxs, hx.2.le⟩
    exact (hI1.union hI2).mono_set hcover
  · intro ha hint
    obtain ⟨s0, hs0, hs1, hnear⟩ := near w h (-a) (by linarith)
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 + a / 2 := ⟨_, rfl⟩
    have hlo := lower w b s0 (fun σ hσ hlt => by
      obtain ⟨h1, h2⟩ := abs_lt.mp (hnear σ hσ hlt)
      linarith)
    have hm : 0 < s0 ^ b * w.P s0 := mul_pos (Real.rpow_pos_of_pos hs0 _) (w.P_pos s0 hs0)
    have hsub : IntegrableOn (weighted w a) (Set.Ioo 0 s0) :=
      hint.mono_set (Set.Ioo_subset_Ioo_right hs1)
    have hg : IntegrableOn (fun σ : ℝ => (s0 ^ b * w.P s0)⁻¹ * weighted w a σ)
        (Set.Ioo 0 s0) := Integrable.const_mul hsub _
    have hcont : ContinuousOn (fun σ : ℝ => σ ^ (a - b)) (Set.Ioo 0 s0) := fun x hx =>
      (Real.hasDerivAt_rpow_const (p := a - b) (Or.inl hx.1.ne')).continuousAt.continuousWithinAt
    have hpow : IntegrableOn (fun σ : ℝ => σ ^ (a - b)) (Set.Ioo 0 s0) := by
      refine Integrable.mono' hg (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun σ hσ => ?_)
      have hσ0 : 0 < σ := hσ.1
      have hsplit : σ ^ a = σ ^ (a - b) * σ ^ b := by
        rw [← Real.rpow_add hσ0, sub_add_cancel]
      have hpow0 : 0 ≤ σ ^ (a - b) := Real.rpow_nonneg hσ0.le _
      rw [Real.norm_of_nonneg hpow0]
      show σ ^ (a - b) ≤ (s0 ^ b * w.P s0)⁻¹ * (σ ^ a * w.P σ)
      rw [inv_mul_eq_div, le_div_iff₀ hm, hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlo σ hσ0 hσ.2.le) hpow0
    have hcon := (rpow_Ioo_iff hs0).mp hpow
    rw [hb] at hcon
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have hI := (h (1/2)).1 (by norm_num)
  have hE : Set.EqOn (weighted w2 (1/2)) (fun σ : ℝ => σ ^ ((1/2:ℝ) - 2)) (Set.Ioo 0 1) := by
    intro σ hσ
    have hσ0 : 0 < σ := hσ.1
    show σ ^ (1/2:ℝ) * (σ * σ)⁻¹ = σ ^ ((1/2:ℝ) - 2)
    rw [Real.rpow_sub hσ0, Real.rpow_two, sq]
    exact (div_eq_mul_inv _ _).symm
  have h2 := (rpow_Ioo_iff one_pos).mp (hI.congr_fun hE measurableSet_Ioo)
  norm_num at h2
