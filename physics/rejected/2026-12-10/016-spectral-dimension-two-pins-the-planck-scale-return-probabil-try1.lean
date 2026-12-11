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
/-- Short-distance scaling window of the return probability: near `σ = 0`
`P σ` lies between a multiple of `σ^(-1/2)` and a multiple of `σ^(-3/2)`,
written without roots as bounds on `σ P²` and `σ³ P²`. -/
def Result (w : World) : Prop :=
  ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∀ σ : ℝ, 0 < σ → σ ≤ δ →
    c ≤ σ * w.P σ ^ 2 ∧ σ ^ 3 * w.P σ ^ 2 ≤ C

-- @@ Proof
lemma specDim_mul (w : World) (σ : ℝ) (hσ : 0 < σ) :
    specDim w σ * w.P σ = -2 * σ * w.P' σ := by
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  unfold specDim specDimOf
  first
    | (field_simp; done)
    | (field_simp; ring)
    | exact div_mul_cancel₀ _ hP

lemma key_lo (w : World) (σ : ℝ) (hσ : 0 < σ) (h1 : 1 < specDim w σ) :
    w.P σ + 2 * σ * w.P' σ < 0 := by
  have hP := w.P_pos σ hσ
  have e := specDim_mul w σ hσ
  have h := mul_lt_mul_of_pos_right h1 hP
  linarith

lemma key_hi (w : World) (σ : ℝ) (hσ : 0 < σ) (h3 : specDim w σ < 3) :
    0 < 3 * w.P σ + 2 * σ * w.P' σ := by
  have hP := w.P_pos σ hσ
  have e := specDim_mul w σ hσ
  have h := mul_lt_mul_of_pos_right h3 hP
  linarith

lemma derivG (w : World) (σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun y : ℝ => y * (w.P y * w.P y))
      (w.P σ * (w.P σ + 2 * σ * w.P' σ)) σ := by
  have hp : HasDerivAt w.P (w.P' σ) σ := w.P_deriv σ hσ
  have hi : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have hpp : HasDerivAt (fun y : ℝ => w.P y * w.P y)
      (w.P' σ * w.P σ + w.P σ * w.P' σ) σ := hp.mul hp
  have h4 : HasDerivAt (fun y : ℝ => y * (w.P y * w.P y))
      (1 * (w.P σ * w.P σ) + σ * (w.P' σ * w.P σ + w.P σ * w.P' σ)) σ := hi.mul hpp
  exact h4.congr_deriv (by ring)

lemma derivH (w : World) (σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun y : ℝ => y * y * y * (w.P y * w.P y))
      (σ * σ * w.P σ * (3 * w.P σ + 2 * σ * w.P' σ)) σ := by
  have hp : HasDerivAt w.P (w.P' σ) σ := w.P_deriv σ hσ
  have hi : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have hpp : HasDerivAt (fun y : ℝ => w.P y * w.P y)
      (w.P' σ * w.P σ + w.P σ * w.P' σ) σ := hp.mul hp
  have h2 : HasDerivAt (fun y : ℝ => y * y) (1 * σ + σ * 1) σ := hi.mul hi
  have h3 : HasDerivAt (fun y : ℝ => y * y * y) ((1 * σ + σ * 1) * σ + σ * σ * 1) σ :=
    h2.mul hi
  have h4 : HasDerivAt (fun y : ℝ => y * y * y * (w.P y * w.P y))
      (((1 * σ + σ * 1) * σ + σ * σ * 1) * (w.P σ * w.P σ)
        + σ * σ * σ * (w.P' σ * w.P σ + w.P σ * w.P' σ)) σ := h3.mul hpp
  exact h4.congr_deriv (by ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ ∈ Set.Ioo (1:ℝ) 3 :=
    h (Ioo_mem_nhds (by norm_num : (1:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have hd : ∀ σ : ℝ, 0 < σ → σ < ε → 1 < specDim w σ ∧ specDim w σ < 3 := by
    intro σ h0 h1
    have hdist : dist σ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h0]
      exact h1
    exact hball hdist h0
  have hGanti : AntitoneOn (fun y : ℝ => y * (w.P y * w.P y)) (Set.Ioo 0 ε) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 ε)
    · exact fun x hx => (derivG w x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (derivG w x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(derivG w x hx.1).deriv]
      have hP := w.P_pos x hx.1
      have hneg := key_lo w x hx.1 (hd x hx.1 hx.2).1
      exact (mul_neg_of_pos_of_neg hP hneg).le
  have hHmono : MonotoneOn (fun y : ℝ => y * y * y * (w.P y * w.P y)) (Set.Ioo 0 ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 ε)
    · exact fun x hx => (derivH w x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (derivH w x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(derivH w x hx.1).deriv]
      have hP := w.P_pos x hx.1
      have hpos := key_hi w x hx.1 (hd x hx.1 hx.2).2
      exact (mul_pos (mul_pos (mul_pos hx.1 hx.1) hP) hpos).le
  have hε2 : 0 < ε / 2 := half_pos hε
  have hmem : ε / 2 ∈ Set.Ioo 0 ε := ⟨hε2, by linarith⟩
  have hPe := w.P_pos (ε / 2) hε2
  refine ⟨ε / 2, hε2, ε / 2 * (w.P (ε / 2) * w.P (ε / 2)),
    mul_pos hε2 (mul_pos hPe hPe),
    ε / 2 * (ε / 2) * (ε / 2) * (w.P (ε / 2) * w.P (ε / 2)),
    mul_pos (mul_pos (mul_pos hε2 hε2) hε2) (mul_pos hPe hPe), ?_⟩
  intro σ hσ hσδ
  have hσm : σ ∈ Set.Ioo 0 ε := ⟨hσ, by linarith⟩
  refine ⟨?_, ?_⟩
  · have h1 := hGanti hσm hmem hσδ
    have e : σ * w.P σ ^ 2 = σ * (w.P σ * w.P σ) := by ring
    rw [e]
    exact h1
  · have h1 := hHmono hσm hmem hσδ
    have e : σ ^ 3 * w.P σ ^ 2 = σ * σ * σ * (w.P σ * w.P σ) := by ring
    rw [e]
    exact h1

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, ?_⟩
  rintro ⟨δ, hδ, c, hc, C, hC, hb⟩
  have hC1 : 0 < C + 1 := by linarith
  have hC1ne : C + 1 ≠ 0 := hC1.ne'
  have hex : ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ s * (C + 1) ≤ 1 := by
    refine ⟨min δ (1 / (C + 1)), lt_min hδ (div_pos one_pos hC1), min_le_left _ _, ?_⟩
    calc min δ (1 / (C + 1)) * (C + 1) ≤ 1 / (C + 1) * (C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC1.le
      _ = 1 := by
          first
            | exact one_div_mul_cancel hC1ne
            | field_simp
  obtain ⟨s, hs0, hsδ, hsC⟩ := hex
  have h2 := (hb s hs0 hsδ).2
  have e : s ^ 3 * w2.P s ^ 2 * s = 1 := by
    have hs : s ≠ 0 := hs0.ne'
    show s ^ 3 * P2 s ^ 2 * s = 1
    unfold P2
    first
      | (field_simp; done)
      | (field_simp; ring)
  have h3 := mul_le_mul_of_nonneg_right h2 hs0.le
  rw [mul_add, mul_one] at hsC
  nlinarith
