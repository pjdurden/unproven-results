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
/-- The short-distance return probability grows strictly more slowly than the
four-dimensional law `P ∝ σ⁻²`: the four-dimensional (Weyl) coefficient vanishes. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

-- @@ Proof
lemma g_deriv (w : World) (σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => x ^ 3 * w.P x ^ 2)
      (σ ^ 2 * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ)) σ := by
  have h := (hasDerivAt_pow 3 σ).mul ((w.P_deriv σ hσ).pow 2)
  convert h using 1
  first
    | (simp only [Pi.pow_apply, Pi.mul_apply]; ring)
    | (simp only [Pi.pow_apply, Pi.mul_apply]; norm_num; ring)
    | (simp only [Pi.pow_apply, Pi.mul_apply]; norm_num)
    | (simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring)
    | (simp [Pi.pow_apply]; ring)
    | (simp [Pi.pow_apply])

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < 3 :=
    hw.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hD : ∀ σ : ℝ, 0 < σ → σ < δ → specDim w σ < 3 := by
    intro σ h0 h1
    apply hsub
    refine ⟨?_, h0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
    exact h1
  have hmono : MonotoneOn (fun x : ℝ => x ^ 3 * w.P x ^ 2) (Set.Ioo 0 δ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun σ => σ ^ 2 * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ)) (convex_Ioo 0 δ)
    · intro x hx
      exact (g_deriv w x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (g_deriv w x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hP := w.P_pos x hx.1
      have hlt := hD x hx.1 hx.2
      unfold specDim specDimOf at hlt
      have hPne : w.P x ≠ 0 := hP.ne'
      have key : -2 * x * w.P' x < 3 * w.P x := by
        have e : -2 * x * w.P' x = (-2 * x * w.P' x / w.P x) * w.P x := by
          field_simp
        rw [e]
        exact mul_lt_mul_of_pos_right hlt hP
      have h3 : 0 ≤ 3 * w.P x + 2 * x * w.P' x := by linarith
      exact mul_nonneg (mul_nonneg (sq_nonneg x) hP.le) h3
  have hbound : ∀ σ : ℝ, 0 < σ → σ < δ / 2 →
      σ ^ 3 * w.P σ ^ 2 ≤ (δ / 2) ^ 3 * w.P (δ / 2) ^ 2 := by
    intro σ h0 h1
    exact hmono ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h1.le
  have hsq : Filter.Tendsto (fun σ : ℝ => (σ ^ 2 * w.P σ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hup : Filter.Tendsto (fun σ : ℝ => σ * ((δ / 2) ^ 3 * w.P (δ / 2) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Filter.Tendsto (fun σ : ℝ => σ * ((δ / 2) ^ 3 * w.P (δ / 2) ^ 2))
          (nhds 0) (nhds (0 * ((δ / 2) ^ 3 * w.P (δ / 2) ^ 2))) :=
        Filter.tendsto_id.mul_const _
      rw [zero_mul] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    have hlt : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ < δ / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards with σ
      exact sq_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hlt] with σ h0 h1
      have h0' : (0:ℝ) < σ := h0
      have hb := hbound σ h0' h1
      calc (σ ^ 2 * w.P σ) ^ 2 = σ * (σ ^ 3 * w.P σ ^ 2) := by ring
        _ ≤ σ * ((δ / 2) ^ 3 * w.P (δ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (le_of_lt h0')
  have hs : Filter.Tendsto (fun σ : ℝ => Real.sqrt ((σ ^ 2 * w.P σ) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) := hsq.sqrt
  rw [Real.sqrt_zero] at hs
  unfold Result
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with σ h0
  have h0' : (0:ℝ) < σ := h0
  exact Real.sqrt_sq (le_of_lt (mul_pos (pow_pos h0' 2) (w.P_pos σ h0')))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have h1 : Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w2.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h0 : (0:ℝ) < σ := hσ
    have hne : σ ≠ 0 := h0.ne'
    show (1:ℝ) = σ ^ 2 * P2 σ
    unfold P2
    rw [show σ ^ 2 = σ * σ by ring]
    exact (mul_inv_cancel₀ (mul_ne_zero hne hne)).symm
  have := tendsto_nhds_unique h h1
  norm_num at this
