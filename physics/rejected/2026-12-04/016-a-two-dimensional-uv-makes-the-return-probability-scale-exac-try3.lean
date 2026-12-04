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
/-- Near the Planck scale the return probability scales exactly like flat
two-dimensional diffusion under every finite rescaling `λ` of diffusion time:
`P(λσ)/P(σ) → 1/λ` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  ∀ l : ℝ, 0 < l →
    Filter.Tendsto (fun σ => w.P (l * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds l⁻¹)

-- @@ Proof
open Filter Set

lemma logP_mvt (w : World) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, Real.log (w.P b) - Real.log (w.P a)
      = -(specDim w c) / 2 * (Real.log b - Real.log a) := by
  have hcontP : ∀ x ∈ Icc a b, ContinuousAt w.P x := fun x hx =>
    (w.P_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt
  have hf : ContinuousOn (fun x => Real.log (w.P x)) (Icc a b) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    exact ((hcontP x hx).log (w.P_pos x hx0).ne').continuousWithinAt
  have hg : ContinuousOn Real.log (Icc a b) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    exact (Real.continuousAt_log hx0.ne').continuousWithinAt
  have hf' : ∀ x ∈ Ioo a b,
      HasDerivAt (fun x => Real.log (w.P x)) (w.P' x / w.P x) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    exact (w.P_deriv x hx0).log (w.P_pos x hx0).ne'
  have hg' : ∀ x ∈ Ioo a b, HasDerivAt Real.log (x⁻¹) x := by
    intro x hx
    exact Real.hasDerivAt_log (ha.trans hx.1).ne'
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x => Real.log (w.P x)) (fun x => w.P' x / w.P x) hab hf hf'
    Real.log (fun x => x⁻¹) hg hg'
  refine ⟨c, hc, ?_⟩
  have hc0 : 0 < c := ha.trans hc.1
  have hcne : c ≠ 0 := hc0.ne'
  have h' : (Real.log b - Real.log a) * (w.P' c / w.P c)
      = (Real.log (w.P b) - Real.log (w.P a)) * c⁻¹ := h
  have h2 : Real.log (w.P b) - Real.log (w.P a)
      = c * ((Real.log b - Real.log a) * (w.P' c / w.P c)) := by
    rw [h']
    field_simp
  show Real.log (w.P b) - Real.log (w.P a)
      = -(-2 * c * w.P' c / w.P c) / 2 * (Real.log b - Real.log a)
  rw [h2]
  ring

lemma logP_bound_lt (w : World) {ε δ : ℝ}
    (hδ : ∀ x, 0 < x → x < δ → |specDim w x - 2| < ε) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < δ) :
    |Real.log (w.P b) - Real.log (w.P a) + (Real.log b - Real.log a)|
      ≤ ε * |Real.log b - Real.log a| := by
  obtain ⟨c, hc, h⟩ := logP_mvt w ha hab
  have hc' := hδ c (ha.trans hc.1) (hc.2.trans hb)
  have e : Real.log (w.P b) - Real.log (w.P a) + (Real.log b - Real.log a)
      = -((specDim w c - 2) / 2) * (Real.log b - Real.log a) := by
    rw [h]; ring
  rw [e, abs_mul, abs_neg, abs_div, abs_two]
  have hL := abs_nonneg (Real.log b - Real.log a)
  have hle : |specDim w c - 2| / 2 ≤ ε := by
    have := abs_nonneg (specDim w c - 2)
    linarith
  exact mul_le_mul_of_nonneg_right hle hL

lemma logP_bound (w : World) {ε δ : ℝ}
    (hδ : ∀ x, 0 < x → x < δ → |specDim w x - 2| < ε) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ha' : a < δ) (hb' : b < δ) :
    |Real.log (w.P b) - Real.log (w.P a) + (Real.log b - Real.log a)|
      ≤ ε * |Real.log b - Real.log a| := by
  rcases lt_trichotomy a b with h | h | h
  · exact logP_bound_lt w hδ ha h hb'
  · subst h; simp
  · have key := logP_bound_lt w hδ hb h ha'
    have e1 : Real.log (w.P b) - Real.log (w.P a) + (Real.log b - Real.log a)
        = -(Real.log (w.P a) - Real.log (w.P b) + (Real.log a - Real.log b)) := by ring
    have e2 : Real.log b - Real.log a = -(Real.log a - Real.log b) := by ring
    rw [e1, abs_neg, e2, abs_neg]
    exact key

lemma log_ratio_tendsto (w : World) (hH : Hypothesis w) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun σ => Real.log (w.P (l * σ)) - Real.log (w.P σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log l)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hL : 0 ≤ |Real.log l| := abs_nonneg _
  have hε' : 0 < ε / (|Real.log l| + 1) := div_pos hε (by linarith)
  unfold Hypothesis at hH
  rw [Metric.tendsto_nhdsWithin_nhds] at hH
  obtain ⟨δ0, hδ0, hδ⟩ := hH (ε / (|Real.log l| + 1)) hε'
  have hδ' : ∀ x, 0 < x → x < δ0 → |specDim w x - 2| < ε / (|Real.log l| + 1) := by
    intro x hx hxδ
    have := hδ (show x ∈ Set.Ioi (0:ℝ) from hx)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxδ)
    rwa [Real.dist_eq] at this
  refine ⟨δ0 / (l + 1), div_pos hδ0 (by linarith), ?_⟩
  intro σ hσ hσd
  have hσ0 : 0 < σ := hσ
  rw [Real.dist_eq, sub_zero, abs_of_pos hσ0] at hσd
  have h1 : σ * (l + 1) < δ0 := (lt_div_iff₀ (by linarith)).mp hσd
  have hp : 0 < σ * l := mul_pos hσ0 hl
  have hs : σ < δ0 := by nlinarith
  have hls : l * σ < δ0 := by nlinarith
  have key := logP_bound w hδ' hσ0 (mul_pos hl hσ0) hs hls
  have hlog : Real.log (l * σ) - Real.log σ = Real.log l := by
    rw [Real.log_mul hl.ne' hσ0.ne']; ring
  rw [hlog] at key
  rw [Real.dist_eq, sub_neg_eq_add]
  calc |Real.log (w.P (l * σ)) - Real.log (w.P σ) + Real.log l|
      ≤ ε / (|Real.log l| + 1) * |Real.log l| := key
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH l hl
  have h : Tendsto (fun σ => Real.exp (Real.log (w.P (l * σ)) - Real.log (w.P σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-Real.log l))) :=
    (Real.continuous_exp.tendsto _).comp (log_ratio_tendsto w hH hl)
  rw [Real.exp_neg, Real.exp_log hl] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  show Real.exp (Real.log (w.P (l * σ)) - Real.log (w.P σ)) = w.P (l * σ) / w.P σ
  rw [Real.exp_sub, Real.exp_log (w.P_pos _ (mul_pos hl hσ0)), Real.exp_log (w.P_pos _ hσ0)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h2 := h 2 (by norm_num)
  have hc : Tendsto (fun σ => w2.P (2 * σ) / w2.P σ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / 4 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : σ ≠ 0 := (show (0:ℝ) < σ from hσ).ne'
    show (1 / 4 : ℝ) = P2 (2 * σ) / P2 σ
    unfold P2
    field_simp
    ring
  have := tendsto_nhds_unique h2 hc
  norm_num at this
