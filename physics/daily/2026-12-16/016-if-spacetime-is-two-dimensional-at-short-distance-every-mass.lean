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
/-- Proper-time integrand of a massless one-loop integral at zero external momentum with
total propagator power `d / 2` (the constant `1/Γ(d/2)` is dropped). Its critical
dimension, where it diverges logarithmically in flat space, is `d`. -/
def loopWeight (w : World) (d : ℝ) (σ : ℝ) : ℝ := σ ^ (d / 2 - 1) * w.P σ

/-- For every `d` strictly between 2 and 4 the massless loop of critical dimension `d` is
finite and positive, and (when `P'` is continuous) the spectral dimension averaged over
scales with the loop integrand as weight is exactly `d`.
For every `d < 2` the massless loop diverges. -/
def Result (w : World) : Prop :=
  (∀ d : ℝ, 2 < d → d < 4 →
    MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0) ∧
    (0 < (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ)) ∧
    (ContinuousOn w.P' (Set.Ioi 0) →
      MeasureTheory.IntegrableOn (fun σ : ℝ => loopWeight w d σ * specDim w σ) (Set.Ioi 0) ∧
      (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ * specDim w σ) /
        (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) = d)) ∧
  (∀ d : ℝ, d < 2 → ¬ MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0))

-- @@ Proof
lemma scale_deriv (w : World) (q σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun y : ℝ => y ^ q * w.P y)
      (σ ^ (q - 1) * w.P σ * (q - specDim w σ / 2)) σ := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ q) (q * σ ^ (q - 1)) σ :=
    Real.hasDerivAt_rpow_const (Or.inl hσ.ne')
  have h2 := h1.mul (w.P_deriv σ hσ)
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have hs : σ ^ (q - 1 + 1) = σ ^ (q - 1) * σ := Real.rpow_add_one hσ.ne' (q - 1)
  rw [sub_add_cancel] at hs
  have hd : specDim w σ * w.P σ = -2 * σ * w.P' σ := by
    unfold specDim specDimOf
    exact div_mul_cancel₀ _ hP
  have key : σ ^ (q - 1) * w.P σ * (q - specDim w σ / 2)
      = q * σ ^ (q - 1) * w.P σ + σ ^ q * w.P' σ := by
    rw [hs]
    linear_combination (-(1 / 2) * σ ^ (q - 1)) * hd
  rw [key]
  exact h2

lemma scale_le (w : World) (q a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ σ ∈ Set.Icc a b, specDim w σ ≤ 2 * q) :
    a ^ q * w.P a ≤ b ^ q * w.P b := by
  have hd : ∀ σ ∈ Set.Icc a b, HasDerivAt (fun y : ℝ => y ^ q * w.P y)
      (σ ^ (q - 1) * w.P σ * (q - specDim w σ / 2)) σ :=
    fun σ hσ => scale_deriv w q σ (lt_of_lt_of_le ha hσ.1)
  have hm : MonotoneOn (fun y : ℝ => y ^ q * w.P y) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ => (hd σ (interior_subset hσ)).differentiableAt.differentiableWithinAt)
      (fun σ hσ => ?_)
    have hσ' : σ ∈ Set.Icc a b := interior_subset hσ
    rw [(hd σ hσ').deriv]
    have h1 := h σ hσ'
    have hp : 0 < σ := lt_of_lt_of_le ha hσ'.1
    exact mul_nonneg (mul_pos (Real.rpow_pos_of_pos hp _) (w.P_pos σ hp)).le (by linarith)
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma scale_ge (w : World) (q a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ σ ∈ Set.Icc a b, 2 * q ≤ specDim w σ) :
    b ^ q * w.P b ≤ a ^ q * w.P a := by
  have hd : ∀ σ ∈ Set.Icc a b, HasDerivAt (fun y : ℝ => y ^ q * w.P y)
      (σ ^ (q - 1) * w.P σ * (q - specDim w σ / 2)) σ :=
    fun σ hσ => scale_deriv w q σ (lt_of_lt_of_le ha hσ.1)
  have hm : AntitoneOn (fun y : ℝ => y ^ q * w.P y) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ => (hd σ (interior_subset hσ)).differentiableAt.differentiableWithinAt)
      (fun σ hσ => ?_)
    have hσ' : σ ∈ Set.Icc a b := interior_subset hσ
    rw [(hd σ hσ').deriv]
    have h1 := h σ hσ'
    have hp : 0 < σ := lt_of_lt_of_le ha hσ'.1
    have h2 : 0 ≤ σ ^ (q - 1) * w.P σ * (specDim w σ / 2 - q) :=
      mul_nonneg (mul_pos (Real.rpow_pos_of_pos hp _) (w.P_pos σ hp)).le (by linarith)
    nlinarith [h2]
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma near_zero (s : Set ℝ) (h : s ∈ nhdsWithin (0:ℝ) (Set.Ioi 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ δ → σ ∈ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨ε / 2, half_pos hε, fun σ h0 h1 => hsub ⟨?_, h0⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
  linarith

lemma pow_split (w : World) (r q σ : ℝ) (hσ : 0 < σ) :
    σ ^ r * w.P σ = σ ^ (r - q) * (σ ^ q * w.P σ) := by
  rw [← mul_assoc, ← Real.rpow_add hσ, sub_add_cancel]

lemma uv_all (w : World) (h : Hypothesis w) (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    ∃ δ C : ℝ, 0 < δ ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ δ → 0 < specDim w σ ∧ specDim w σ < 5) ∧
      (∀ r σ : ℝ, 0 < σ → σ ≤ δ → σ ^ r * w.P σ ≤ C * σ ^ (r - (2 + d) / 4)) := by
  have h' : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  have hI : Set.Ioo (0:ℝ) ((2 + d) / 2) ∈ nhds (2:ℝ) :=
    Ioo_mem_nhds (by norm_num) (by linarith)
  have hs : specDim w ⁻¹' Set.Ioo (0:ℝ) ((2 + d) / 2) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := h' hI
  obtain ⟨δ, hδ, H⟩ := near_zero _ hs
  have H' : ∀ σ : ℝ, 0 < σ → σ ≤ δ → 0 < specDim w σ ∧ specDim w σ < (2 + d) / 2 :=
    fun σ h0 h1 => H σ h0 h1
  refine ⟨δ, δ ^ ((2 + d) / 4) * w.P δ, hδ, fun σ h0 h1 => ⟨(H' σ h0 h1).1, ?_⟩,
    fun r σ h0 h1 => ?_⟩
  · have h2 := (H' σ h0 h1).2
    linarith
  · have hb : σ ^ ((2 + d) / 4) * w.P σ ≤ δ ^ ((2 + d) / 4) * w.P δ := by
      refine scale_le w ((2 + d) / 4) σ δ h0 h1 (fun τ hτ => ?_)
      have h2 := (H' τ (lt_of_lt_of_le h0 hτ.1) hτ.2).2
      linarith
    calc σ ^ r * w.P σ
        = σ ^ (r - (2 + d) / 4) * (σ ^ ((2 + d) / 4) * w.P σ) := pow_split w r _ σ h0
      _ ≤ σ ^ (r - (2 + d) / 4) * (δ ^ ((2 + d) / 4) * w.P δ) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h0.le _)
      _ = δ ^ ((2 + d) / 4) * w.P δ * σ ^ (r - (2 + d) / 4) := mul_comm _ _

lemma ir_all (w : World) (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    ∃ R K : ℝ, 0 < R ∧
      (∀ σ : ℝ, R ≤ σ → 0 < specDim w σ ∧ specDim w σ < 5) ∧
      (∀ r σ : ℝ, R ≤ σ → σ ^ r * w.P σ ≤ K * σ ^ (r - (4 + d) / 4)) := by
  have h' : Filter.Tendsto (specDim w) Filter.atTop (nhds 4) := w.ir_four
  have hI : Set.Ioo ((4 + d) / 2) (5:ℝ) ∈ nhds (4:ℝ) :=
    Ioo_mem_nhds (by linarith) (by norm_num)
  have hs : specDim w ⁻¹' Set.Ioo ((4 + d) / 2) (5:ℝ) ∈ (Filter.atTop : Filter ℝ) := h' hI
  obtain ⟨a, H⟩ := Filter.mem_atTop_sets.mp hs
  have hR : (0:ℝ) < max a 1 := lt_of_lt_of_le one_pos (le_max_right a 1)
  have H' : ∀ σ : ℝ, max a 1 ≤ σ → (4 + d) / 2 < specDim w σ ∧ specDim w σ < 5 :=
    fun σ h1 => H σ (le_trans (le_max_left a 1) h1)
  refine ⟨max a 1, (max a 1) ^ ((4 + d) / 4) * w.P (max a 1), hR,
    fun σ h1 => ⟨?_, (H' σ h1).2⟩, fun r σ h1 => ?_⟩
  · have h2 := (H' σ h1).1
    linarith
  · have h0 : 0 < σ := lt_of_lt_of_le hR h1
    have hb : σ ^ ((4 + d) / 4) * w.P σ ≤ (max a 1) ^ ((4 + d) / 4) * w.P (max a 1) := by
      refine scale_ge w ((4 + d) / 4) (max a 1) σ hR h1 (fun τ hτ => ?_)
      have h2 := (H' τ hτ.1).1
      linarith
    calc σ ^ r * w.P σ
        = σ ^ (r - (4 + d) / 4) * (σ ^ ((4 + d) / 4) * w.P σ) := pow_split w r _ σ h0
      _ ≤ σ ^ (r - (4 + d) / 4) * ((max a 1) ^ ((4 + d) / 4) * w.P (max a 1)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h0.le _)
      _ = (max a 1) ^ ((4 + d) / 4) * w.P (max a 1) * σ ^ (r - (4 + d) / 4) := mul_comm _ _

lemma weight_pos (w : World) (d σ : ℝ) (hσ : 0 < σ) : 0 < loopWeight w d σ :=
  mul_pos (Real.rpow_pos_of_pos hσ _) (w.P_pos σ hσ)

lemma weight_cont (w : World) (d : ℝ) : ContinuousOn (loopWeight w d) (Set.Ioi 0) :=
  fun σ hσ => (scale_deriv w (d / 2 - 1) σ hσ).continuousAt.continuousWithinAt

lemma int_of_bounds (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Ioi 0)) (a b δ R C K : ℝ)
    (ha : -1 < a) (hb : b < -1) (hδ : 0 < δ) (hR : 0 < R)
    (h0 : ∀ σ : ℝ, 0 < σ → σ ≤ δ → |g σ| ≤ C * σ ^ a)
    (h1 : ∀ σ : ℝ, R ≤ σ → |g σ| ≤ K * σ ^ b) :
    MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
  have I1 : MeasureTheory.IntegrableOn g (Set.Ioc 0 δ) := by
    have hp0 : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a) (Set.Ioc 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)
    have hp : MeasureTheory.IntegrableOn (fun σ : ℝ => C * σ ^ a) (Set.Ioc 0 δ) :=
      MeasureTheory.Integrable.const_mul hp0 C
    have hc : ContinuousOn g (Set.Ioc 0 δ) := hg.mono (fun x hx => Set.mem_Ioi.mpr hx.1)
    refine MeasureTheory.Integrable.mono' hp (hc.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun σ hσ => ?_)
    rw [Real.norm_eq_abs]
    exact h0 σ hσ.1 hσ.2
  have I2 : MeasureTheory.IntegrableOn g (Set.Icc δ R) := by
    have hc : ContinuousOn g (Set.Icc δ R) :=
      hg.mono (fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le hδ hx.1))
    exact hc.integrableOn_Icc
  have I3 : MeasureTheory.IntegrableOn g (Set.Ioi R) := by
    have hp0 : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ b) (Set.Ioi R) :=
      integrableOn_Ioi_rpow_of_lt hb hR
    have hp : MeasureTheory.IntegrableOn (fun σ : ℝ => K * σ ^ b) (Set.Ioi R) :=
      MeasureTheory.Integrable.const_mul hp0 K
    have hc : ContinuousOn g (Set.Ioi R) :=
      hg.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans hR (Set.mem_Ioi.mp hx)))
    refine MeasureTheory.Integrable.mono' hp (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun σ hσ => ?_)
    rw [Real.norm_eq_abs]
    exact h1 σ (le_of_lt (Set.mem_Ioi.mp hσ))
  refine ((I1.union I2).union I3).mono_set (fun x hx => ?_)
  by_cases h : x ≤ δ
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · by_cases h' : x ≤ R
    · exact Or.inl (Or.inr ⟨(not_le.mp h).le, h'⟩)
    · exact Or.inr (Set.mem_Ioi.mpr (not_le.mp h'))

lemma weight_int (w : World) (h : Hypothesis w) (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0) := by
  obtain ⟨δ, C, hδ, _, hC⟩ := uv_all w h d hd hd4
  obtain ⟨R, K, hR, _, hK⟩ := ir_all w d hd hd4
  refine int_of_bounds (loopWeight w d) (weight_cont w d)
    (d / 2 - 1 - (2 + d) / 4) (d / 2 - 1 - (4 + d) / 4) δ R C K
    (by linarith) (by linarith) hδ hR (fun σ h0 h1 => ?_) (fun σ h1 => ?_)
  · rw [abs_of_pos (weight_pos w d σ h0)]
    exact hC (d / 2 - 1) σ h0 h1
  · rw [abs_of_pos (weight_pos w d σ (lt_of_lt_of_le hR h1))]
    exact hK (d / 2 - 1) σ h1

lemma specDim_cont (w : World) (hP' : ContinuousOn w.P' (Set.Ioi 0)) :
    ContinuousOn (specDim w) (Set.Ioi 0) := by
  have hPc : ContinuousOn w.P (Set.Ioi 0) :=
    fun σ hσ => (w.P_deriv σ hσ).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (fun σ : ℝ => -2 * σ) (Set.Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have h2 : ContinuousOn (fun σ : ℝ => -2 * σ * w.P' σ) (Set.Ioi 0) := h1.mul hP'
  have h3 : ContinuousOn (fun σ : ℝ => -2 * σ * w.P' σ / w.P σ) (Set.Ioi 0) :=
    h2.div hPc (fun σ hσ => (w.P_pos σ hσ).ne')
  exact h3

lemma weight_dim_int (w : World) (h : Hypothesis w) (hP' : ContinuousOn w.P' (Set.Ioi 0))
    (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    MeasureTheory.IntegrableOn (fun σ : ℝ => loopWeight w d σ * specDim w σ) (Set.Ioi 0) := by
  obtain ⟨δ, C, hδ, hD, hC⟩ := uv_all w h d hd hd4
  obtain ⟨R, K, hR, hD', hK⟩ := ir_all w d hd hd4
  refine int_of_bounds (fun σ : ℝ => loopWeight w d σ * specDim w σ)
    ((weight_cont w d).mul (specDim_cont w hP'))
    (d / 2 - 1 - (2 + d) / 4) (d / 2 - 1 - (4 + d) / 4) δ R (5 * C) (5 * K)
    (by linarith) (by linarith) hδ hR (fun σ h0 h1 => ?_) (fun σ h1 => ?_)
  · show |loopWeight w d σ * specDim w σ| ≤ 5 * C * σ ^ (d / 2 - 1 - (2 + d) / 4)
    have hW := weight_pos w d σ h0
    have hDs := hD σ h0 h1
    rw [abs_of_pos (mul_pos hW hDs.1)]
    have e1 : loopWeight w d σ * specDim w σ ≤ loopWeight w d σ * 5 :=
      mul_le_mul_of_nonneg_left hDs.2.le hW.le
    have e2 : loopWeight w d σ ≤ C * σ ^ (d / 2 - 1 - (2 + d) / 4) := hC (d / 2 - 1) σ h0 h1
    calc loopWeight w d σ * specDim w σ ≤ loopWeight w d σ * 5 := e1
      _ ≤ (C * σ ^ (d / 2 - 1 - (2 + d) / 4)) * 5 :=
          mul_le_mul_of_nonneg_right e2 (by norm_num)
      _ = 5 * C * σ ^ (d / 2 - 1 - (2 + d) / 4) := by ring
  · show |loopWeight w d σ * specDim w σ| ≤ 5 * K * σ ^ (d / 2 - 1 - (4 + d) / 4)
    have hW := weight_pos w d σ (lt_of_lt_of_le hR h1)
    have hDs := hD' σ h1
    rw [abs_of_pos (mul_pos hW hDs.1)]
    have e1 : loopWeight w d σ * specDim w σ ≤ loopWeight w d σ * 5 :=
      mul_le_mul_of_nonneg_left hDs.2.le hW.le
    have e2 : loopWeight w d σ ≤ K * σ ^ (d / 2 - 1 - (4 + d) / 4) := hK (d / 2 - 1) σ h1
    calc loopWeight w d σ * specDim w σ ≤ loopWeight w d σ * 5 := e1
      _ ≤ (K * σ ^ (d / 2 - 1 - (4 + d) / 4)) * 5 :=
          mul_le_mul_of_nonneg_right e2 (by norm_num)
      _ = 5 * K * σ ^ (d / 2 - 1 - (4 + d) / 4) := by ring

lemma weight_integral_pos (w : World) (d : ℝ)
    (I : MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0)) :
    0 < (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) := by
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have h12' : (1:ℝ) < 2 := by norm_num
  have hsub : Set.Ioc (1:ℝ) 2 ⊆ Set.Ioi 0 :=
    fun x hx => Set.mem_Ioi.mpr (lt_trans one_pos hx.1)
  have hii : IntervalIntegrable (loopWeight w d) MeasureTheory.volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr (I.mono_set hsub)
  have p1 : 0 < ∫ x in (1:ℝ)..2, loopWeight w d x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hii
      (fun x hx => weight_pos w d x (lt_trans one_pos hx.1)) h12'
  rw [intervalIntegral.integral_of_le h12] at p1
  have hp : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))), 0 ≤ loopWeight w d x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => (weight_pos w d x hx).le)
  refine lt_of_lt_of_le p1 ?_
  first
    | exact MeasureTheory.integral_mono_measure
        (MeasureTheory.Measure.restrict_mono hsub le_rfl) hp I
    | exact MeasureTheory.setIntegral_mono_set I hp
        (Filter.Eventually.of_forall fun x hx => hsub hx)
    | exact MeasureTheory.setIntegral_mono_set I hp
        (Filter.Eventually.of_forall hsub)
    | exact MeasureTheory.setIntegral_mono_set I hp
        (HasSubset.Subset.eventuallyLE hsub)

lemma bdry_zero (w : World) (h : Hypothesis w) (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    ContinuousWithinAt (fun y : ℝ => y ^ (d / 2) * w.P y) (Set.Ici 0) 0 := by
  obtain ⟨δ, C, hδ, _, hC⟩ := uv_all w h d hd hd4
  have hd0 : d / 2 ≠ 0 := (by linarith : (0:ℝ) < d / 2).ne'
  have hG0 : (0:ℝ) ^ (d / 2) * w.P 0 = 0 := by
    rw [Real.zero_rpow hd0, zero_mul]
  have he : 0 < d / 2 - (2 + d) / 4 := by linarith
  have hg : Filter.Tendsto (fun σ : ℝ => C * σ ^ (d / 2 - (2 + d) / 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : ContinuousAt (fun σ : ℝ => σ ^ (d / 2 - (2 + d) / 4)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr he.le)
    have h3 : Filter.Tendsto (fun σ : ℝ => σ ^ (d / 2 - (2 + d) / 4)) (nhds 0)
        (nhds ((0:ℝ) ^ (d / 2 - (2 + d) / 4))) := h1
    rw [Real.zero_rpow he.ne'] at h3
    have h4 : Filter.Tendsto (fun σ : ℝ => C * σ ^ (d / 2 - (2 + d) / 4))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * 0)) :=
      (h3.mono_left nhdsWithin_le_nhds).const_mul C
    rw [mul_zero] at h4
    exact h4
  have ev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < σ ∧ σ ≤ δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with σ h1 h2
    exact ⟨Set.mem_Ioi.mp h1, (Set.mem_Iio.mp h2).le⟩
  refine continuousWithinAt_Ioi_iff_Ici.mp ?_
  show Filter.Tendsto (fun y : ℝ => y ^ (d / 2) * w.P y) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((0:ℝ) ^ (d / 2) * w.P 0))
  rw [hG0]
  exact squeeze_zero'
    (ev.mono fun σ hσ => (mul_pos (Real.rpow_pos_of_pos hσ.1 _) (w.P_pos σ hσ.1)).le)
    (ev.mono fun σ hσ => hC (d / 2) σ hσ.1 hσ.2) hg

lemma bdry_top (w : World) (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    Filter.Tendsto (fun y : ℝ => y ^ (d / 2) * w.P y) Filter.atTop (nhds 0) := by
  obtain ⟨R, K, hR, _, hK⟩ := ir_all w d hd hd4
  have he : 0 < (4 + d) / 4 - d / 2 := by linarith
  have hg : Filter.Tendsto (fun σ : ℝ => K * σ ^ (d / 2 - (4 + d) / 4))
      Filter.atTop (nhds 0) := by
    have e : d / 2 - (4 + d) / 4 = -((4 + d) / 4 - d / 2) := by ring
    rw [e]
    have h4 : Filter.Tendsto (fun σ : ℝ => K * σ ^ (-((4 + d) / 4 - d / 2)))
        Filter.atTop (nhds (K * 0)) := (tendsto_rpow_neg_atTop he).const_mul K
    rw [mul_zero] at h4
    exact h4
  have ev : ∀ᶠ σ in (Filter.atTop : Filter ℝ), R ≤ σ := Filter.eventually_ge_atTop R
  exact squeeze_zero'
    (ev.mono fun σ hσ => (mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hR hσ) _)
      (w.P_pos σ (lt_of_lt_of_le hR hσ))).le)
    (ev.mono fun σ hσ => hK (d / 2) σ hσ) hg

lemma sum_rule (w : World) (h : Hypothesis w) (hP' : ContinuousOn w.P' (Set.Ioi 0))
    (d : ℝ) (hd : 2 < d) (hd4 : d < 4) :
    (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ * specDim w σ) /
      (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) = d := by
  have I1 := weight_int w h d hd hd4
  have I2 := weight_dim_int w h hP' d hd hd4
  have hA := weight_integral_pos w d I1
  have i1 : MeasureTheory.Integrable (fun σ : ℝ => d / 2 * loopWeight w d σ)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    MeasureTheory.Integrable.const_mul I1 (d / 2)
  have i2 : MeasureTheory.Integrable
      (fun σ : ℝ => 1 / 2 * (loopWeight w d σ * specDim w σ))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    MeasureTheory.Integrable.const_mul I2 (1 / 2)
  have hint : MeasureTheory.IntegrableOn
      (fun σ : ℝ => d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ))
      (Set.Ioi 0) := MeasureTheory.Integrable.sub i1 i2
  have hder : ∀ σ ∈ Set.Ioi (0:ℝ), HasDerivAt (fun y : ℝ => y ^ (d / 2) * w.P y)
      (d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ)) σ := by
    intro σ hσ
    have h1 := scale_deriv w (d / 2) σ hσ
    have e : σ ^ (d / 2 - 1) * w.P σ * (d / 2 - specDim w σ / 2)
        = d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ) := by
      unfold loopWeight
      ring
    rw [← e]
    exact h1
  have hG : (∫ σ in Set.Ioi (0:ℝ),
      (d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ)))
      = 0 - (0:ℝ) ^ (d / 2) * w.P 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun y : ℝ => y ^ (d / 2) * w.P y)
      (f' := fun σ : ℝ =>
        d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ))
      (bdry_zero w h d hd hd4) hder hint (bdry_top w d hd hd4)
  have hd0 : d / 2 ≠ 0 := (by linarith : (0:ℝ) < d / 2).ne'
  rw [Real.zero_rpow hd0, zero_mul, sub_zero] at hG
  have e1 : (∫ σ in Set.Ioi (0:ℝ),
      (d / 2 * loopWeight w d σ - 1 / 2 * (loopWeight w d σ * specDim w σ)))
      = (∫ σ in Set.Ioi (0:ℝ), d / 2 * loopWeight w d σ)
        - (∫ σ in Set.Ioi (0:ℝ), 1 / 2 * (loopWeight w d σ * specDim w σ)) :=
    MeasureTheory.integral_sub i1 i2
  have e2 : (∫ σ in Set.Ioi (0:ℝ), d / 2 * loopWeight w d σ)
      = d / 2 * (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) :=
    MeasureTheory.integral_const_mul _ _
  have e3 : (∫ σ in Set.Ioi (0:ℝ), 1 / 2 * (loopWeight w d σ * specDim w σ))
      = 1 / 2 * (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ * specDim w σ) :=
    MeasureTheory.integral_const_mul _ _
  rw [e1, e2, e3] at hG
  rw [div_eq_iff hA.ne']
  linarith

lemma not_int_of_inv_le (f : ℝ → ℝ) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ σ : ℝ, 0 < σ → σ ≤ δ → c * σ⁻¹ ≤ f σ) :
    ¬ MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
  intro hf
  have h1 : MeasureTheory.IntegrableOn f (Set.Ioc 0 δ) :=
    hf.mono_set (fun x hx => Set.mem_Ioi.mpr hx.1)
  have hm : Measurable (fun σ : ℝ => c * σ⁻¹) := measurable_inv.const_mul c
  have h2 : MeasureTheory.IntegrableOn (fun σ : ℝ => c * σ⁻¹) (Set.Ioc 0 δ) := by
    refine MeasureTheory.Integrable.mono' h1 hm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun σ hσ => ?_)
    have hi : 0 < σ⁻¹ := inv_pos.mpr hσ.1
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc hi)]
    exact h σ hσ.1 hσ.2
  have h5 : MeasureTheory.IntegrableOn (fun σ : ℝ => σ⁻¹) (Set.Ioc 0 δ) := by
    have h4 : MeasureTheory.IntegrableOn (fun σ : ℝ => c⁻¹ * (c * σ⁻¹)) (Set.Ioc 0 δ) :=
      MeasureTheory.Integrable.const_mul h2 c⁻¹
    have heq : (fun σ : ℝ => c⁻¹ * (c * σ⁻¹)) = fun σ : ℝ => σ⁻¹ := by
      funext σ
      exact inv_mul_cancel_left₀ hc.ne' _
    rw [heq] at h4
    exact h4
  have h3 : IntervalIntegrable (fun σ : ℝ => σ⁻¹) MeasureTheory.volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr h5
  rcases intervalIntegrable_inv_iff.mp h3 with h6 | h6
  · exact hδ.ne h6
  · exact h6 Set.left_mem_uIcc

lemma weight_not_int (w : World) (h : Hypothesis w) (d : ℝ) (hd : d < 2) :
    ¬ MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0) := by
  have h' : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  have hI : Set.Ioi d ∈ nhds (2:ℝ) := Ioi_mem_nhds hd
  have hs : specDim w ⁻¹' Set.Ioi d ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := h' hI
  obtain ⟨δ, hδ, H⟩ := near_zero _ hs
  have H' : ∀ σ : ℝ, 0 < σ → σ ≤ δ → d < specDim w σ := fun σ h0 h1 => H σ h0 h1
  refine not_int_of_inv_le (loopWeight w d) (δ ^ (d / 2) * w.P δ) δ
    (mul_pos (Real.rpow_pos_of_pos hδ _) (w.P_pos δ hδ)) hδ (fun σ h0 h1 => ?_)
  have hb : δ ^ (d / 2) * w.P δ ≤ σ ^ (d / 2) * w.P σ := by
    refine scale_ge w (d / 2) σ δ h0 h1 (fun τ hτ => ?_)
    have h2 := H' τ (lt_of_lt_of_le h0 hτ.1) hτ.2
    linarith
  have hs2 : σ ^ (d / 2 - 1 + 1) = σ ^ (d / 2 - 1) * σ := Real.rpow_add_one h0.ne' (d / 2 - 1)
  rw [sub_add_cancel] at hs2
  have e : σ ^ (d / 2) * w.P σ = loopWeight w d σ * σ := by
    unfold loopWeight
    rw [hs2]
    ring
  rw [e] at hb
  rw [← div_eq_mul_inv, div_le_iff₀ h0]
  exact hb

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  refine ⟨fun d hd hd4 => ?_, fun d hd => weight_not_int w h d hd⟩
  have I1 := weight_int w h d hd hd4
  exact ⟨I1, weight_integral_pos w d I1, fun hP' =>
    ⟨weight_dim_int w h hP' d hd hd4, sum_rule w h hP' d hd hd4⟩⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have hI : MeasureTheory.IntegrableOn (loopWeight w2 3) (Set.Ioi 0) :=
    (h.1 3 (by norm_num) (by norm_num)).1
  refine not_int_of_inv_le (loopWeight w2 3) 1 1 one_pos one_pos (fun σ h0 h1 => ?_) hI
  show 1 * σ⁻¹ ≤ σ ^ ((3:ℝ) / 2 - 1) * (σ * σ)⁻¹
  have hne : σ ≠ 0 := h0.ne'
  have hexp : (3:ℝ) / 2 - 1 ≤ 1 := by norm_num
  have h3 : σ ^ (1:ℝ) ≤ σ ^ ((3:ℝ) / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 hexp
  rw [Real.rpow_one] at h3
  have e : 1 * σ⁻¹ = σ * (σ * σ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne]
  rw [e]
  exact mul_le_mul_of_nonneg_right h3 (inv_pos.mpr (mul_pos h0 h0)).le
