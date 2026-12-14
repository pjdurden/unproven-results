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
/-- Short-distance scaling of the return probability: for every fixed ratio `lam > 0`
of diffusion times, `P (lam σ) / P σ → 1 / lam` as `σ → 0⁺` (the two-dimensional law). -/
def Result (w : World) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    Filter.Tendsto (fun σ : ℝ => w.P (lam * σ) / w.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds lam⁻¹)

-- @@ Proof
/-- `g σ = log (σ P σ)`. -/
def gLog (w : World) (σ : ℝ) : ℝ := Real.log (σ * w.P σ)

lemma gLog_deriv (w : World) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (gLog w) ((2 - specDim w t) / (2 * t)) t := by
  have hP := w.P_pos t ht
  have hP0 : w.P t ≠ 0 := hP.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun y : ℝ => y * w.P y) (1 * w.P t + t * w.P' t) t :=
    (hasDerivAt_id' t).mul (w.P_deriv t ht)
  have hne : t * w.P t ≠ 0 := (mul_pos ht hP).ne'
  have h2 := h1.log hne
  have heq : (1 * w.P t + t * w.P' t) / (t * w.P t) = (2 - specDim w t) / (2 * t) := by
    unfold specDim specDimOf
    first
      | (field_simp; ring)
      | field_simp
      | (rw [div_eq_div_iff hne (by positivity)]; field_simp; ring)
  unfold gLog
  rw [← heq]
  exact h2

lemma gLog_ratio (w : World) (hw : Hypothesis w) (lam : ℝ) (hlam : 0 < lam) :
    Filter.Tendsto (fun σ : ℝ => gLog w (lam * σ) - gLog w σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨m, hm1, hml, hm0⟩ : ∃ m : ℝ, m ≤ 1 ∧ m ≤ lam ∧ 0 < m :=
    ⟨min 1 lam, min_le_left _ _, min_le_right _ _, lt_min one_pos hlam⟩
  obtain ⟨M, hM1, hMl, hM0⟩ : ∃ M : ℝ, 1 ≤ M ∧ lam ≤ M ∧ 0 < M :=
    ⟨max 1 lam, le_max_left _ _, le_max_right _ _,
      lt_of_lt_of_le one_pos (le_max_left _ _)⟩
  have hA : 0 < |lam - 1| + 1 := by positivity
  obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = ε * m / (|lam - 1| + 1) := ⟨_, rfl⟩
  have he'0 : 0 < e' := by rw [he']; positivity
  unfold Hypothesis at hw
  rw [Metric.tendsto_nhdsWithin_nhds] at hw
  obtain ⟨δ0, hδ0, hδ⟩ := hw e' he'0
  refine ⟨δ0 / M, by positivity, ?_⟩
  intro σ hσ hσd
  have hσ0 : 0 < σ := hσ
  rw [Real.dist_eq, sub_zero, abs_of_pos hσ0] at hσd
  have hMσ : M * σ < δ0 := by
    rw [lt_div_iff₀ hM0] at hσd
    nlinarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = e' / (2 * (m * σ)) := ⟨_, rfl⟩
  have hbound : ∀ t ∈ Set.Icc (m * σ) (M * σ), ‖(2 - specDim w t) / (2 * t)‖ ≤ C := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hm0 hσ0) ht.1
    have hd : dist (specDim w t) 2 < e' := by
      apply hδ (show t ∈ Set.Ioi (0:ℝ) from ht0)
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith [ht.2]
    rw [Real.dist_eq] at hd
    have hd' : |2 - specDim w t| ≤ e' := by
      rw [abs_sub_comm]; exact hd.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t), hC,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmt := ht.1
    nlinarith [abs_nonneg (2 - specDim w t),
      mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ 2 * (m * σ)),
      mul_le_mul_of_nonneg_left hmt he'0.le]
  have hderiv : ∀ t ∈ Set.Icc (m * σ) (M * σ),
      HasDerivWithinAt (gLog w) ((2 - specDim w t) / (2 * t)) (Set.Icc (m * σ) (M * σ)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hm0 hσ0) ht.1
    exact (gLog_deriv w t ht0).hasDerivWithinAt
  have hx : σ ∈ Set.Icc (m * σ) (M * σ) := ⟨by nlinarith, by nlinarith⟩
  have hy : lam * σ ∈ Set.Icc (m * σ) (M * σ) := ⟨by nlinarith, by nlinarith⟩
  have key := (convex_Icc (m * σ) (M * σ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hx hy
  rw [Real.dist_eq, sub_zero]
  simp only [Real.norm_eq_abs] at key
  have habs : |lam * σ - σ| = |lam - 1| * σ := by
    rw [show lam * σ - σ = (lam - 1) * σ by ring, abs_mul, abs_of_pos hσ0]
  rw [habs] at key
  have hfin : C * (|lam - 1| * σ) < ε := by
    have hm0' : m ≠ 0 := hm0.ne'
    have hσ0' : σ ≠ 0 := hσ0.ne'
    have hA' : |lam - 1| + 1 ≠ 0 := hA.ne'
    have h1 : C * (|lam - 1| * σ) = ε * (|lam - 1| / (2 * (|lam - 1| + 1))) := by
      rw [hC, he']
      first
        | (field_simp; ring)
        | field_simp
    rw [h1]
    have h2 : |lam - 1| / (2 * (|lam - 1| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [abs_nonneg (lam - 1)]
    nlinarith [mul_lt_mul_of_pos_left h2 hε]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw lam hlam
  have h := gLog_ratio w hw lam hlam
  have he : Filter.Tendsto (fun σ => lam⁻¹ * Real.exp (gLog w (lam * σ) - gLog w σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam⁻¹ * Real.exp 0)) :=
    tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp h)
  rw [Real.exp_zero, mul_one] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  have hP1 := w.P_pos σ hσ0
  have hP2 := w.P_pos (lam * σ) (mul_pos hlam hσ0)
  have hP1' : w.P σ ≠ 0 := hP1.ne'
  have hP2' : w.P (lam * σ) ≠ 0 := hP2.ne'
  have hσ' : σ ≠ 0 := hσ0.ne'
  have hl' : lam ≠ 0 := hlam.ne'
  unfold gLog
  rw [Real.exp_sub, Real.exp_log (mul_pos (mul_pos hlam hσ0) hP2),
    Real.exp_log (mul_pos hσ0 hP1)]
  first
    | (field_simp; ring)
    | field_simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h2 := h 2 (by norm_num)
  have h4 : Filter.Tendsto (fun σ : ℝ => w2.P (2 * σ) / w2.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1:ℝ) / 4)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : (σ:ℝ) ≠ 0 := (show (0:ℝ) < σ from hσ).ne'
    show (1:ℝ) / 4 = P2 (2 * σ) / P2 σ
    unfold P2
    first
      | (field_simp; ring)
      | field_simp
  have := tendsto_nhds_unique h2 h4
  norm_num at this
