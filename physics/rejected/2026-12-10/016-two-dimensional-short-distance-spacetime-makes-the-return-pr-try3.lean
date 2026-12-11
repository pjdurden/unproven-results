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
/-- Short-distance scaling law of the return probability: for every fixed factor
`c > 0`, rescaling the diffusion time by `c` multiplies the return probability
by `1/c` in the limit `σ → 0⁺` (two-dimensional heat-kernel scaling). -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 0 < c →
    Filter.Tendsto (fun σ : ℝ => w.P (c * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c⁻¹)

-- @@ Proof
lemma F_deriv (w : World) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (w.P (Real.exp u)) + u)
      (w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t) + 1) t := by
  have hP : HasDerivAt (fun u : ℝ => w.P (Real.exp u)) (w.P' (Real.exp t) * Real.exp t) t :=
    (w.P_deriv _ (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  have hne : w.P (Real.exp t) ≠ 0 := (w.P_pos _ (Real.exp_pos t)).ne'
  exact (hP.log hne).add (hasDerivAt_id' t)

lemma F_deriv_eq (w : World) (s : ℝ) (hs : 0 < s) :
    w.P' s * s / w.P s + 1 = (2 - specDim w s) / 2 := by
  have hne : w.P s ≠ 0 := (w.P_pos s hs).ne'
  unfold specDim specDimOf
  first
    | (field_simp; ring)
    | field_simp

lemma log_ratio (w : World) (h : Hypothesis w) (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun σ : ℝ => Real.log (w.P (c * σ)) - Real.log (w.P σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log c)) := by
  have h' : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη0, hηε'⟩ : ∃ η : ℝ, 0 < η ∧ η * (|Real.log c| + 1) = ε :=
    ⟨ε / (|Real.log c| + 1), div_pos hε (by positivity), by
      have hne : |Real.log c| + 1 ≠ 0 := by positivity
      first
        | field_simp
        | exact div_mul_cancel₀ _ hne⟩
  have hηε : η * |Real.log c| + η = ε := by rw [← hηε']; ring
  have hd := (Metric.tendsto_nhds.mp h') η hη0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hd
  obtain ⟨δ, hδ, hδP⟩ := hd
  have hbound : ∀ t ∈ Set.Iio (Real.log δ),
      ‖w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t) + 1‖ ≤ η := by
    intro t ht
    have he : 0 < Real.exp t := Real.exp_pos t
    have hlt : Real.exp t < δ := by
      have := Real.exp_lt_exp.mpr (Set.mem_Iio.mp ht)
      rwa [Real.exp_log hδ] at this
    have hdist : dist (Real.exp t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos he]
      exact hlt
    have hclose := hδP hdist he
    rw [Real.dist_eq] at hclose
    rw [F_deriv_eq w _ he, Real.norm_eq_abs, abs_div, abs_two]
    have hsc : |2 - specDim w (Real.exp t)| = |specDim w (Real.exp t) - 2| := abs_sub_comm _ _
    rw [hsc]
    have := abs_nonneg (specDim w (Real.exp t) - 2)
    linarith
  have hr : 0 < δ / (c + 1) := div_pos hδ (by linarith)
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ < δ / (c + 1) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / (c + 1), hr, fun y hy _ => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    exact lt_of_abs_lt hy
  filter_upwards [hev, self_mem_nhdsWithin] with σ hσd hσ
  have hσ0 : (0:ℝ) < σ := hσ
  have hcσ : 0 < c * σ := mul_pos hc hσ0
  have hmul : σ * (c + 1) < δ := (lt_div_iff₀ (by linarith : (0:ℝ) < c + 1)).mp hσd
  have hexp : σ * (c + 1) = c * σ + σ := by ring
  rw [hexp] at hmul
  have h1 : σ < δ := by linarith
  have h2 : c * σ < δ := by linarith
  have hx : Real.log σ ∈ Set.Iio (Real.log δ) := Real.log_lt_log hσ0 h1
  have hy : Real.log (c * σ) ∈ Set.Iio (Real.log δ) := Real.log_lt_log hcσ h2
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => Real.log (w.P (Real.exp u)) + u)
    (f' := fun t => w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t) + 1)
    (fun t _ => (F_deriv w t).hasDerivWithinAt) hbound (convex_Iio _) hx hy
  try dsimp only at key
  rw [Real.exp_log hσ0, Real.exp_log hcσ, Real.log_mul hc.ne' hσ0.ne'] at key
  simp only [Real.norm_eq_abs, add_sub_cancel_right] at key
  have hk := abs_le.mp key
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hlc := abs_nonneg (Real.log c)
  constructor
  · linarith [hk.1, hk.2]
  · linarith [hk.1, hk.2]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h c hc
  have hl := log_ratio w h c hc
  have hexp : Filter.Tendsto
      (fun σ : ℝ => Real.exp (Real.log (w.P (c * σ)) - Real.log (w.P σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-Real.log c))) :=
    (Real.continuous_exp.tendsto _).comp hl
  rw [Real.exp_neg, Real.exp_log hc] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : (0:ℝ) < σ := hσ
  rw [Real.exp_sub, Real.exp_log (w.P_pos _ (mul_pos hc hσ0)), Real.exp_log (w.P_pos _ hσ0)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h2 := h 2 (by norm_num)
  have h4 : Filter.Tendsto (fun σ : ℝ => w2.P (2 * σ) / w2.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : σ ≠ 0 := (show (0:ℝ) < σ from hσ).ne'
    show (1:ℝ) / 4 = P2 (2 * σ) / P2 σ
    unfold P2
    first
      | (field_simp; ring)
      | field_simp
  have := tendsto_nhds_unique h2 h4
  norm_num at this
