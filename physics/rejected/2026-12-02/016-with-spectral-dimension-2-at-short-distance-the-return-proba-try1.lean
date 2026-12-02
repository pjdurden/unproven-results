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
/-- The return probability diverges at short diffusion times, with the quantitative
bound `σ · P(σ)² > c`, i.e. `P(σ) > √(c/σ)`. -/
def Result (w : World) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → c < σ * (w.P σ * w.P σ)) ∧
  (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → M < w.P σ)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis specDim at hw
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), 1 < specDimOf w.P w.P' σ :=
    hw.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2))
  have hev' : {σ : ℝ | 1 < specDimOf w.P w.P' σ} ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev'
  have hd : ∀ σ : ℝ, 0 < σ → σ < ε → 1 < specDimOf w.P w.P' σ := by
    intro σ h0 h1
    have hm : σ ∈ Metric.ball (0:ℝ) ε ∩ Set.Ioi 0 := by
      refine ⟨?_, h0⟩
      first
        | (rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]; exact h1)
        | simp [Metric.mem_ball, abs_of_pos h0, h1]
    exact hball hm
  obtain ⟨s0, hs0, hs0ε⟩ : ∃ s0 : ℝ, 0 < s0 ∧ s0 < ε := ⟨ε / 2, by linarith, by linarith⟩
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * (w.P y * w.P y))
      (1 * (w.P x * w.P x) + x * (w.P' x * w.P x + w.P x * w.P' x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hP := w.P_deriv x hx
    exact h1.mul (hP.mul hP)
  have hneg : ∀ x : ℝ, 0 < x → x < ε →
      1 * (w.P x * w.P x) + x * (w.P' x * w.P x + w.P x * w.P' x) < 0 := by
    intro x hx hxε
    have hPx := w.P_pos x hx
    have hne : w.P x ≠ 0 := hPx.ne'
    have hdx := hd x hx hxε
    unfold specDimOf at hdx
    have hc : -2 * x * w.P' x / w.P x * w.P x = -2 * x * w.P' x := by
      first
        | exact div_mul_cancel₀ _ hne
        | (rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one])
        | field_simp
    have h2 : 1 * w.P x < -2 * x * w.P' x / w.P x * w.P x :=
      mul_lt_mul_of_pos_right hdx hPx
    rw [hc] at h2
    have h3 : w.P x + 2 * x * w.P' x < 0 := by linarith
    have h4 : 1 * (w.P x * w.P x) + x * (w.P' x * w.P x + w.P x * w.P' x)
        = w.P x * (w.P x + 2 * x * w.P' x) := by ring
    rw [h4]
    exact mul_neg_of_pos_of_neg hPx h3
  have hmono : ∀ σ : ℝ, 0 < σ → σ < s0 →
      s0 * (w.P s0 * w.P s0) < σ * (w.P σ * w.P σ) := by
    intro σ hσ hσs
    have hcont : ContinuousOn (fun y : ℝ => y * (w.P y * w.P y)) (Set.Icc σ s0) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le hσ hy.1
      exact (hderiv y hy0).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
      (fun y : ℝ => y * (w.P y * w.P y))
      (fun x : ℝ => 1 * (w.P x * w.P x) + x * (w.P' x * w.P x + w.P x * w.P' x))
      hσs hcont (fun x hx => hderiv x (lt_trans hσ hx.1))
    have hcn := hneg c (lt_trans hσ hc.1) (lt_trans hc.2 hs0ε)
    have key : (s0 * (w.P s0 * w.P s0) - σ * (w.P σ * w.P σ)) / (s0 - σ) < 0 :=
      lt_of_eq_of_lt hceq.symm hcn
    have hpos : 0 < s0 - σ := sub_pos.mpr hσs
    by_contra hcon
    have hcon' : σ * (w.P σ * w.P σ) ≤ s0 * (w.P s0 * w.P s0) := not_lt.mp hcon
    have := div_nonneg (sub_nonneg.mpr hcon') hpos.le
    linarith
  have hc0 : 0 < s0 * (w.P s0 * w.P s0) :=
    mul_pos hs0 (mul_pos (w.P_pos s0 hs0) (w.P_pos s0 hs0))
  refine ⟨⟨_, hc0, s0, hs0, fun σ h0 h1 => hmono σ h0 h1⟩, ?_⟩
  intro M
  have hMp : 0 < M * M + 1 := add_pos_of_nonneg_of_pos (mul_self_nonneg M) one_pos
  refine ⟨min s0 (s0 * (w.P s0 * w.P s0) / (M * M + 1)), lt_min hs0 (div_pos hc0 hMp), ?_⟩
  intro σ h0 h1
  have h1a : σ < s0 := lt_of_lt_of_le h1 (min_le_left _ _)
  have h1b : σ < s0 * (w.P s0 * w.P s0) / (M * M + 1) := lt_of_lt_of_le h1 (min_le_right _ _)
  have h1c : σ * (M * M + 1) < s0 * (w.P s0 * w.P s0) := by
    have := mul_lt_mul_of_pos_right h1b hMp
    first
      | (rw [div_mul_cancel₀ _ hMp.ne'] at this; exact this)
      | (rw [div_mul_eq_mul_div, mul_div_assoc, div_self hMp.ne', mul_one] at this; exact this)
      | exact (lt_div_iff₀ hMp).mp h1b
  have hm := hmono σ h0 h1a
  have hPσ := w.P_pos σ h0
  by_contra hle
  have hle' : w.P σ ≤ M := not_lt.mp hle
  have hPP : w.P σ * w.P σ ≤ M * M := mul_self_le_mul_self hPσ.le hle'
  have h5 : σ * (w.P σ * w.P σ) ≤ σ * (M * M) := mul_le_mul_of_nonneg_left hPP h0.le
  have h6 : σ * (M * M + 1) = σ * (M * M) + σ := by ring
  linarith

/-! A world that is 4-dimensional at long distances but has a finite return
probability: `P σ = 1/(1+σ²)`, `d_S = 4 - 4/(1+σ²)`. -/

def P3 (σ : ℝ) : ℝ := (1 + σ * σ)⁻¹
def P3' (σ : ℝ) : ℝ := -(1 * σ + σ * 1) / (1 + σ * σ) ^ 2

lemma P3_pos' (σ : ℝ) : 0 < 1 + σ * σ :=
  add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg σ)

lemma P3_eq (σ : ℝ) : specDimOf P3 P3' σ = 4 - 4 / (1 + σ * σ) := by
  have h1 : (1 + σ * σ) ≠ 0 := (P3_pos' σ).ne'
  unfold specDimOf P3 P3'
  first
    | (field_simp; ring)
    | field_simp

lemma P3_deriv (σ : ℝ) : HasDerivAt P3 (P3' σ) σ := by
  have hne : 1 + σ * σ ≠ 0 := (P3_pos' σ).ne'
  have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have h2 : HasDerivAt (fun y : ℝ => 1 + y * y) (1 * σ + σ * 1) σ :=
    (h1.mul h1).const_add 1
  have h3 : HasDerivAt (fun y : ℝ => (1 + y * y)⁻¹)
      (-(1 * σ + σ * 1) / (1 + σ * σ) ^ 2) σ := h2.inv hne
  exact h3

lemma P3_le_one (σ : ℝ) : P3 σ ≤ 1 := by
  unfold P3
  have hx : 0 < 1 + σ * σ := P3_pos' σ
  have hσσ : 0 ≤ σ * σ := mul_self_nonneg σ
  have hinv : (1 + σ * σ)⁻¹ * (1 + σ * σ) = 1 := by
    first
      | exact inv_mul_cancel₀ hx.ne'
      | field_simp
  have hpos : 0 < (1 + σ * σ)⁻¹ := inv_pos.mpr hx
  have e : (1 + σ * σ)⁻¹ * (1 + σ * σ)
      = (1 + σ * σ)⁻¹ + (1 + σ * σ)⁻¹ * (σ * σ) := by ring
  have hn : 0 ≤ (1 + σ * σ)⁻¹ * (σ * σ) := mul_nonneg hpos.le hσσ
  linarith

def w3 : World where
  P := P3
  P' := P3'
  P_pos := fun σ _ => inv_pos.mpr (P3_pos' σ)
  P_deriv := fun σ _ => P3_deriv σ
  ir_four := by
    have hg : Filter.Tendsto (fun σ : ℝ => 1 + σ * σ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := fun σ : ℝ => σ)
        (fun σ => by nlinarith [sq_nonneg (σ - 1), sq_nonneg σ]) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun σ : ℝ => 4 / (1 + σ * σ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hg
    have h3 : Filter.Tendsto (fun σ : ℝ => 4 - 4 / (1 + σ * σ)) Filter.atTop (nhds (4 - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    exact h3.congr' ((Filter.eventually_gt_atTop 0).mono fun σ _ => (P3_eq σ).symm)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w3, fun h => ?_⟩
  obtain ⟨δ, hδ, hP⟩ := h.2 1
  have hσ : 0 < δ / 2 := by linarith
  have h1 := hP (δ / 2) hσ (by linarith)
  have h3 : w3.P (δ / 2) ≤ 1 := P3_le_one (δ / 2)
  linarith
