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
/-- The return probability is suppressed relative to the flat four-dimensional law
`P ∝ σ^(-2)` at short distances: `σ² P(σ) → 0` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  -- step 1: eventually the spectral dimension is below 3
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < 3 :=
    h.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3))
  obtain ⟨δ, hδ0, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hsub : ∀ σ ∈ Set.Ioo (0:ℝ) δ, specDim w σ < 3 := by
    intro σ hσ
    have hd : dist σ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]
      exact hσ.2
    exact hball hd hσ.1
  -- step 2: derivative of σ³ P²
  have hd : ∀ σ ∈ Set.Ioo (0:ℝ) δ, HasDerivAt (fun y : ℝ => y * y * y * (w.P y * w.P y))
      (σ ^ 2 * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ)) σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
    have hP := w.P_deriv σ hσ.1
    have h2 : HasDerivAt (fun y : ℝ => y * y * y * (w.P y * w.P y))
        (((1 * σ + σ * 1) * σ + σ * σ * 1) * (w.P σ * w.P σ)
          + σ * σ * σ * (w.P' σ * w.P σ + w.P σ * w.P' σ)) σ :=
      ((h1.mul h1).mul h1).mul (hP.mul hP)
    exact h2.congr_deriv (by ring)
  have hpos : ∀ σ ∈ Set.Ioo (0:ℝ) δ,
      0 ≤ σ ^ 2 * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ) := by
    intro σ hσ
    have hP := w.P_pos σ hσ.1
    have h3 : specDim w σ < 3 := hsub σ hσ
    unfold specDim specDimOf at h3
    rw [div_lt_iff₀ hP] at h3
    have hk : 0 < 3 * w.P σ + 2 * σ * w.P' σ := by linarith
    exact mul_nonneg (mul_nonneg (sq_nonneg σ) hP.le) hk.le
  -- step 3: monotonicity
  have hmono : MonotoneOn (fun y : ℝ => y * y * y * (w.P y * w.P y)) (Set.Ioo 0 δ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 δ)
      (f' := fun σ => σ ^ 2 * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ))
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · rw [interior_Ioo]
      exact hpos
  have hb : δ / 2 ∈ Set.Ioo (0:ℝ) δ := ⟨by linarith, by linarith⟩
  -- step 4: the bound (σ² P)² ≤ σ C
  have hbound : ∀ σ ∈ Set.Ioo (0:ℝ) (δ / 2),
      (σ ^ 2 * w.P σ) ^ 2 ≤ σ * (δ / 2 * (δ / 2) * (δ / 2) * (w.P (δ / 2) * w.P (δ / 2))) := by
    intro σ hσ
    have hσ' : σ ∈ Set.Ioo (0:ℝ) δ := ⟨hσ.1, by linarith [hσ.2]⟩
    have hm : σ * σ * σ * (w.P σ * w.P σ)
        ≤ δ / 2 * (δ / 2) * (δ / 2) * (w.P (δ / 2) * w.P (δ / 2)) :=
      hmono hσ' hb (by linarith [hσ.2])
    have e : (σ ^ 2 * w.P σ) ^ 2 = σ * (σ * σ * σ * (w.P σ * w.P σ)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm hσ.1.le
  have hlin : ∀ C : ℝ, Filter.Tendsto (fun σ : ℝ => σ * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro C
    have hc : Filter.Tendsto (fun σ : ℝ => σ * C) (nhds 0) (nhds 0) :=
      (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  have hmem : Set.Ioo (0:ℝ) (δ / 2) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (δ / 2), isOpen_Iio, ?_, ?_⟩
    · show (0:ℝ) < δ / 2
      linarith
    · intro x hx
      exact ⟨hx.2, hx.1⟩
  have hsq : Filter.Tendsto (fun σ : ℝ => (σ ^ 2 * w.P σ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlin (δ / 2 * (δ / 2) * (δ / 2) * (w.P (δ / 2) * w.P (δ / 2))))
      (Filter.Eventually.of_forall (fun σ => sq_nonneg _))
      (Filter.eventually_of_mem hmem hbound)
  -- step 5: square root
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs
  unfold Result
  refine hs.congr' ?_
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun σ hσ => by
    show Real.sqrt ((σ ^ 2 * w.P σ) ^ 2) = σ ^ 2 * w.P σ
    exact Real.sqrt_sq (mul_nonneg (sq_nonneg σ) (w.P_pos σ hσ).le))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have h1 : Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w2.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => by
      have hσ' : σ ≠ 0 := ne_of_gt hσ
      have hss : σ * σ ≠ 0 := mul_ne_zero hσ' hσ'
      show (1:ℝ) = σ ^ 2 * P2 σ
      unfold P2
      rw [sq, mul_inv_cancel₀ hss])
  have := tendsto_nhds_unique h h1
  norm_num at this
