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
/-- Short-distance suppression of the return probability relative to the
four-dimensional law `P σ ∝ σ⁻²`: `σ² P(σ) → 0` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

-- @@ Proof
def cubeSq (w : World) (y : ℝ) : ℝ := y * y * y * (w.P y * w.P y)

def cubeSq' (w : World) (y : ℝ) : ℝ :=
  ((1 * y + y * 1) * y + y * y * 1) * (w.P y * w.P y)
    + y * y * y * (w.P' y * w.P y + w.P y * w.P' y)

lemma cubeSq_deriv (w : World) (σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (cubeSq w) (cubeSq' w σ) σ := by
  have hid : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have hP := w.P_deriv σ hσ
  have h := ((hid.mul hid).mul hid).mul (hP.mul hP)
  exact h

lemma cubeSq'_nonneg (w : World) (σ : ℝ) (hσ : 0 < σ) (h3 : specDim w σ < 3) :
    0 ≤ cubeSq' w σ := by
  have hP := w.P_pos σ hσ
  have h3' : -2 * σ * w.P' σ / w.P σ < 3 := h3
  have key : -2 * σ * w.P' σ < 3 * w.P σ := by
    first
      | exact (div_lt_iff₀ hP).mp h3'
      | (rw [div_lt_iff hP] at h3'; exact h3')
      | (have e2 : -2 * σ * w.P' σ / w.P σ * w.P σ = -2 * σ * w.P' σ := by field_simp
         nlinarith [mul_lt_mul_of_pos_right h3' hP])
  have e : cubeSq' w σ = σ * σ * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ) := by
    unfold cubeSq'; ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg hσ.le hσ.le) hP.le) (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < 3 :=
    h (Iio_mem_nhds (by norm_num : (2:ℝ) < 3))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hlt : ∀ σ ∈ Set.Ioo (0:ℝ) δ, specDim w σ < 3 := by
    intro σ hσ
    have hd : dist σ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]; exact hσ.2
    exact hball hd hσ.1
  have hc0 : 0 < δ / 2 := by linarith
  have hcδ : δ / 2 < δ := by linarith
  have hcont : ContinuousOn (cubeSq w) (Set.Ioo 0 δ) :=
    fun x hx => (cubeSq_deriv w x hx.1).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (cubeSq w) (Set.Ioo 0 δ) := by
    first
      | exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := cubeSq' w) (convex_Ioo 0 δ) hcont
          (fun x hx => (cubeSq_deriv w x (by rw [interior_Ioo] at hx; exact hx.1)).hasDerivWithinAt)
          (fun x hx => cubeSq'_nonneg w x (by rw [interior_Ioo] at hx; exact hx.1)
            (hlt x (by rw [interior_Ioo] at hx; exact hx)))
      | exact monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) hcont
          (fun x hx => (cubeSq_deriv w x
            (by rw [interior_Ioo] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ioo] at hx
            rw [(cubeSq_deriv w x hx.1).deriv]
            exact cubeSq'_nonneg w x hx.1 (hlt x hx))
  have hbound : ∀ σ ∈ Set.Ioo (0:ℝ) (δ / 2),
      (σ ^ 2 * w.P σ) ^ 2 ≤ σ * cubeSq w (δ / 2) := by
    intro σ hσ
    have hm : cubeSq w σ ≤ cubeSq w (δ / 2) :=
      hmono ⟨hσ.1, by linarith [hσ.2]⟩ ⟨hc0, hcδ⟩ hσ.2.le
    have e : (σ ^ 2 * w.P σ) ^ 2 = σ * cubeSq w σ := by unfold cubeSq; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm hσ.1.le
  have hnear : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ ∈ Set.Ioo 0 (δ / 2) := by
    have a : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    have b : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ < δ / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds hc0)
    exact (a.and b).mono fun σ hσ => ⟨hσ.1, hσ.2⟩
  have hup : Filter.Tendsto (fun σ : ℝ => σ * cubeSq w (δ / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have t : Filter.Tendsto (fun σ : ℝ => σ * cubeSq w (δ / 2)) (nhds 0)
        (nhds (0 * cubeSq w (δ / 2))) := Filter.tendsto_id.mul tendsto_const_nhds
    rw [zero_mul] at t
    exact t.mono_left nhdsWithin_le_nhds
  have hsq : Filter.Tendsto (fun σ : ℝ => (σ ^ 2 * w.P σ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ)) tendsto_const_nhds hup
      (hnear.mono fun σ _ => sq_nonneg _) (hnear.mono fun σ hσ => hbound σ hσ)
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs
  unfold Result
  apply hs.congr'
  exact hnear.mono fun σ hσ => by
    show Real.sqrt ((σ ^ 2 * w.P σ) ^ 2) = σ ^ 2 * w.P σ
    exact Real.sqrt_sq (mul_nonneg (sq_nonneg σ) (w.P_pos σ hσ.1).le)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have h1 : Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w2.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => by
      have hne : σ ≠ 0 := (show (0:ℝ) < σ from hσ).ne'
      show (1:ℝ) = σ ^ 2 * P2 σ
      unfold P2
      rw [pow_two, mul_inv_cancel₀ (mul_ne_zero hne hne)])
  have := tendsto_nhds_unique h h1
  norm_num at this
