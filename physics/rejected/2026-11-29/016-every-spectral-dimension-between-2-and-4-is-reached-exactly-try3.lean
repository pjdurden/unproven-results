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
/-- `-2 log P(e^s)`: the log return probability in logarithmic diffusion time. -/
def logP (w : World) (s : ℝ) : ℝ := -2 * Real.log (w.P (Real.exp s))

/-- The spectral dimension read in logarithmic diffusion time `s = log σ`. -/
def logSpec (w : World) (s : ℝ) : ℝ := specDim w (Real.exp s)

/-- Every dimension strictly between 2 and 4 is the exact spectral dimension
at some positive diffusion time. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c

-- @@ Proof
lemma logP_hasDeriv (w : World) (t : ℝ) : HasDerivAt (logP w) (logSpec w t) t := by
  have hpos : 0 < w.P (Real.exp t) := w.P_pos _ (Real.exp_pos t)
  have hP : HasDerivAt w.P (w.P' (Real.exp t)) (Real.exp t) := w.P_deriv _ (Real.exp_pos t)
  have hc : HasDerivAt (fun y : ℝ => w.P (Real.exp y)) (w.P' (Real.exp t) * Real.exp t) t :=
    hP.comp t (Real.hasDerivAt_exp t)
  have hl : HasDerivAt (fun y : ℝ => Real.log (w.P (Real.exp y)))
      (w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t)) t :=
    hc.log hpos.ne'
  have hm : HasDerivAt (fun y : ℝ => -2 * Real.log (w.P (Real.exp y)))
      (-2 * (w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t))) t :=
    hl.const_mul (-2)
  have he : logSpec w t = -2 * (w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t)) := by
    show -2 * Real.exp t * w.P' (Real.exp t) / w.P (Real.exp t) = _
    ring
  rw [he]
  exact hm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro c hc2 hc4
  have hT : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hw
  have hIR : Filter.Tendsto (specDim w) Filter.atTop (nhds 4) := w.ir_four
  have e1 : Filter.Eventually (fun x : ℝ => x < c) (nhds (2:ℝ)) := by
    first
      | exact gt_mem_nhds hc2
      | exact eventually_lt_nhds hc2
      | exact Iio_mem_nhds hc2
  have e2 : Filter.Eventually (fun x : ℝ => c < x) (nhds (4:ℝ)) := by
    first
      | exact lt_mem_nhds hc4
      | exact eventually_gt_nhds hc4
      | exact Ioi_mem_nhds hc4
  obtain ⟨σ₀, hlow, hσ₀⟩ := ((hT.eventually e1).and eventually_mem_nhdsWithin).exists
  have h0 : 0 < σ₀ := hσ₀
  obtain ⟨σ₁, hhigh, hσ₁⟩ :=
    ((hIR.eventually e2).and (Filter.eventually_gt_atTop σ₀)).exists
  have hab : Real.log σ₀ < Real.log σ₁ := Real.log_lt_log h0 hσ₁
  have hder : ∀ x ∈ Set.Icc (Real.log σ₀) (Real.log σ₁),
      HasDerivWithinAt (logP w) (logSpec w x) (Set.Icc (Real.log σ₀) (Real.log σ₁)) x :=
    fun x _ => (logP_hasDeriv w x).hasDerivWithinAt
  have ha : logSpec w (Real.log σ₀) < c := by
    show specDim w (Real.exp (Real.log σ₀)) < c
    rw [Real.exp_log h0]
    exact hlow
  have hb : c < logSpec w (Real.log σ₁) := by
    show c < specDim w (Real.exp (Real.log σ₁))
    rw [Real.exp_log (h0.trans hσ₁)]
    exact hhigh
  have key : c ∈ (logSpec w) '' Set.Icc (Real.log σ₀) (Real.log σ₁) := by
    first
      | exact Set.image_subset (logSpec w) Set.Ioo_subset_Icc_self
          (exists_hasDerivWithinAt_eq_of_gt_of_lt hab.le hder ha hb)
      | exact (Set.ordConnected_Icc.image_hasDerivWithinAt hder).out
          (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hab.le))
          (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr hab.le)) ⟨ha.le, hb.le⟩
  obtain ⟨t, _, ht⟩ := key
  exact ⟨Real.exp t, Real.exp_pos t, ht⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  obtain ⟨σ, hσ, hs⟩ := h 3 (by norm_num) (by norm_num)
  have h4 : specDim w2 σ = 4 := P2_eq σ hσ
  rw [h4] at hs
  norm_num at hs
