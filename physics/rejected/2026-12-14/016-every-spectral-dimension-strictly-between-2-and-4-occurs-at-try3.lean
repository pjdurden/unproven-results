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
/-- Every effective dimension strictly between 2 and 4 is realised exactly at some
diffusion scale `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d

-- @@ Proof
/-- On logarithmic scale, the spectral dimension is the derivative of `-2 log P(e^t)`. -/
lemma hasDerivAt_logscale (w : World) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -2 * Real.log (w.P (Real.exp s)))
      (specDim w (Real.exp t)) t := by
  have he : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hP : HasDerivAt w.P (w.P' (Real.exp t)) (Real.exp t) :=
    w.P_deriv _ (Real.exp_pos t)
  have hc : HasDerivAt (fun s : ℝ => w.P (Real.exp s))
      (w.P' (Real.exp t) * Real.exp t) t := hP.comp t he
  have hpos : w.P (Real.exp t) ≠ 0 := (w.P_pos _ (Real.exp_pos t)).ne'
  have hl : HasDerivAt (fun s : ℝ => Real.log (w.P (Real.exp s)))
      (w.P' (Real.exp t) * Real.exp t / w.P (Real.exp t)) t := hc.log hpos
  have hm := hl.const_mul (-2)
  convert hm using 1
  unfold specDim specDimOf
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h d hd2 hd4
  have hIR : Filter.Tendsto (specDimOf w.P w.P') Filter.atTop (nhds 4) := w.ir_four
  have hUV : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  have f1 : ∀ᶠ σ in Filter.atTop, d < specDimOf w.P w.P' σ :=
    hIR.eventually (lt_mem_nhds hd4)
  have f2 : ∀ᶠ σ in (Filter.atTop : Filter ℝ), (0:ℝ) < σ :=
    Filter.eventually_gt_atTop 0
  obtain ⟨σ2, hσ2d, hσ2pos⟩ := (f1.and f2).exists
  have hσ2pos' : (0:ℝ) < σ2 := hσ2pos
  have hσ2d' : d < specDim w σ2 := hσ2d
  have e1 : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < d :=
    hUV.eventually (gt_mem_nhds hd2)
  have e2 : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ ∈ Set.Ioi (0:ℝ) :=
    eventually_mem_nhdsWithin
  have e3 : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ < σ2 :=
    nhdsWithin_le_nhds (gt_mem_nhds hσ2pos')
  obtain ⟨σ1, ⟨hσ1d, hσ1pos⟩, hσ12⟩ := ((e1.and e2).and e3).exists
  have hσ1pos' : (0:ℝ) < σ1 := hσ1pos
  have hσ1d' : specDim w σ1 < d := hσ1d
  have hσ12' : σ1 < σ2 := hσ12
  have hab : Real.log σ1 ≤ Real.log σ2 := Real.log_le_log hσ1pos' hσ12'.le
  have hderiv : ∀ x ∈ Set.Icc (Real.log σ1) (Real.log σ2),
      HasDerivWithinAt (fun s : ℝ => -2 * Real.log (w.P (Real.exp s)))
        ((fun s : ℝ => specDim w (Real.exp s)) x)
        (Set.Icc (Real.log σ1) (Real.log σ2)) x :=
    fun x _ => (hasDerivAt_logscale w x).hasDerivWithinAt
  have h1 : (fun s : ℝ => specDim w (Real.exp s)) (Real.log σ1) < d := by
    show specDim w (Real.exp (Real.log σ1)) < d
    rw [Real.exp_log hσ1pos']
    exact hσ1d'
  have h2 : d < (fun s : ℝ => specDim w (Real.exp s)) (Real.log σ2) := by
    show d < specDim w (Real.exp (Real.log σ2))
    rw [Real.exp_log hσ2pos']
    exact hσ2d'
  obtain ⟨t, _, ht⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hab hderiv h1 h2
  exact ⟨Real.exp t, Real.exp_pos t, ht⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  obtain ⟨σ, hσ, he⟩ := h 3 (by norm_num) (by norm_num)
  have h4 := P2_eq σ hσ
  have he' : specDimOf P2 P2' σ = 3 := he
  linarith
