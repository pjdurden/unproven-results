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
/-- At short distances the return probability scales exactly like `1/σ`:
for every fixed rescaling factor `k > 0`, `P(kσ)/P(σ) → 1/k` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  ∀ k : ℝ, 0 < k →
    Filter.Tendsto (fun σ => w.P (k * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds k⁻¹)

-- @@ Proof
/-- log of the return probability measured in units of the diffusion area. -/
def logArea (w : World) (t : ℝ) : ℝ := Real.log (t * w.P t)

lemma logArea_hasDerivAt (w : World) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (logArea w) ((1 * w.P t + t * w.P' t) / (t * w.P t)) t := by
  have hP := w.P_pos t ht
  have h1 : HasDerivAt (fun y => y * w.P y) (1 * w.P t + t * w.P' t) t :=
    (hasDerivAt_id' t).mul (w.P_deriv t ht)
  have h2 := h1.log (mul_pos ht hP).ne'
  exact h2

lemma logArea_deriv_eq (w : World) (t : ℝ) (ht : 0 < t) :
    (1 * w.P t + t * w.P' t) / (t * w.P t) = (2 - specDim w t) / (2 * t) := by
  have hP := (w.P_pos t ht).ne'
  have ht' := ht.ne'
  unfold specDim specDimOf
  first
    | (field_simp; ring)
    | field_simp

lemma w2_ratio (σ : ℝ) (hσ : 0 < σ) : w2.P (2 * σ) / w2.P σ = 1 / 4 := by
  have h2 : σ ≠ 0 := hσ.ne'
  show P2 (2 * σ) / P2 σ = 1 / 4
  unfold P2
  first
    | (field_simp; ring)
    | field_simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw k hk
  unfold Hypothesis at hw
  have hlim : Filter.Tendsto (fun σ => logArea w (k * σ) - logArea w σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = min 1 k := ⟨_, rfl⟩
    obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max 1 k := ⟨_, rfl⟩
    obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = |k - 1| := ⟨_, rfl⟩
    have hm : 0 < m := by rw [hm_def]; exact lt_min one_pos hk
    have hM : 0 < M := by rw [hM_def]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    have hA : 0 ≤ A := by rw [hA_def]; exact abs_nonneg _
    have hA1 : A + 1 ≠ 0 := (by linarith : (0:ℝ) < A + 1).ne'
    have hm0 : m ≠ 0 := hm.ne'
    obtain ⟨e, he, heq⟩ : ∃ e : ℝ, 0 < e ∧ e * (A + 1) = ε * m := by
      refine ⟨ε * m / (A + 1), div_pos (mul_pos hε hm) (by linarith), ?_⟩
      first
        | field_simp
        | exact div_mul_cancel₀ _ hA1
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hw e he
    refine ⟨δ / M, div_pos hδ hM, ?_⟩
    intro σ hσ hσδ
    have hσ0 : 0 < σ := hσ
    have hσne : σ ≠ 0 := hσ0.ne'
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ0] at hσδ
    rw [Real.dist_eq, sub_zero]
    show |logArea w (k * σ) - logArea w σ| < ε
    have hMσ : M * σ < δ := by
      rw [lt_div_iff₀ hM] at hσδ
      linarith
    have f1 : m * σ ≤ σ :=
      mul_le_of_le_one_left hσ0.le (by rw [hm_def]; exact min_le_left _ _)
    have f2 : m * σ ≤ k * σ :=
      mul_le_mul_of_nonneg_right (by rw [hm_def]; exact min_le_right _ _) hσ0.le
    have f3 : σ ≤ M * σ :=
      le_mul_of_one_le_left hσ0.le (by rw [hM_def]; exact le_max_left _ _)
    have f4 : k * σ ≤ M * σ :=
      mul_le_mul_of_nonneg_right (by rw [hM_def]; exact le_max_right _ _) hσ0.le
    have hmσ : 0 < m * σ := mul_pos hm hσ0
    have hrange : ∀ t ∈ Set.uIcc σ (k * σ), m * σ ≤ t ∧ t < δ := by
      intro t ht
      rcases Set.mem_uIcc.mp ht with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hderiv : ∀ t ∈ Set.uIcc σ (k * σ),
        HasDerivWithinAt (logArea w) ((1 * w.P t + t * w.P' t) / (t * w.P t))
          (Set.uIcc σ (k * σ)) t := by
      intro t ht
      have h1 := (hrange t ht).1
      exact (logArea_hasDerivAt w t (by linarith)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.uIcc σ (k * σ),
        ‖(1 * w.P t + t * w.P' t) / (t * w.P t)‖ ≤ e / (2 * (m * σ)) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hrange t ht
      have ht0 : 0 < t := by linarith
      rw [logArea_deriv_eq w t ht0, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : (0:ℝ) < 2 * t)]
      have hd : dist (specDim w t) 2 < e :=
        hδb (show t ∈ Set.Ioi (0:ℝ) from ht0)
          (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact h2)
      rw [Real.dist_eq, abs_sub_comm] at hd
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      calc |2 - specDim w t| * (2 * (m * σ)) ≤ e * (2 * (m * σ)) :=
            mul_le_mul_of_nonneg_right hd.le (by linarith)
        _ ≤ e * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) he.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => (1 * w.P t + t * w.P' t) / (t * w.P t))
      hderiv hbound (convex_uIcc σ (k * σ)) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [Real.norm_eq_abs] at hmvt
    have hdiff : |k * σ - σ| = A * σ := by
      rw [hA_def, show k * σ - σ = (k - 1) * σ by ring, abs_mul, abs_of_pos hσ0]
    rw [hdiff] at hmvt
    have hC : e / (2 * (m * σ)) * (A * σ) = e * A / (2 * m) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [hC] at hmvt
    have hlt : e * A / (2 * m) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have heq' : e * A + e = ε * m := by rw [← heq]; ring
      nlinarith [mul_pos hε hm]
    exact lt_of_le_of_lt hmvt hlt
  have he0 : Filter.Tendsto (fun σ => Real.exp (logArea w (k * σ) - logArea w σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hlim
    rw [Real.exp_zero] at this
    exact this
  have hfin := (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℝ => k⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds k⁻¹)).mul he0
  rw [mul_one] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  show k⁻¹ * Real.exp (logArea w (k * σ) - logArea w σ) = w.P (k * σ) / w.P σ
  have hσ0 : 0 < σ := hσ
  have hkσ : 0 < k * σ := mul_pos hk hσ0
  have hP1 := w.P_pos σ hσ0
  have hP2 := w.P_pos (k * σ) hkσ
  have hk0 : k ≠ 0 := hk.ne'
  have hσne : σ ≠ 0 := hσ0.ne'
  have hP1ne : w.P σ ≠ 0 := hP1.ne'
  unfold logArea
  rw [Real.exp_sub, Real.exp_log (mul_pos hkσ hP2), Real.exp_log (mul_pos hσ0 hP1)]
  first
    | (field_simp; ring)
    | field_simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h1 := h 2 (by norm_num)
  have h4 : Filter.Tendsto (fun σ => w2.P (2 * σ) / w2.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) :=
    tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun σ hσ => (w2_ratio σ hσ).symm)
  have := tendsto_nhds_unique h1 h4
  norm_num at this
