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
/-- Every effective dimension strictly between the ultraviolet value 2 and the
infrared value 4 is realised exactly at some finite diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d

-- @@ Proof
/-- derivative of `log P σ + (d/2) log σ` -/
def dl (w : World) (d : ℝ) (x : ℝ) : ℝ := w.P' x / w.P x + d / 2 * x⁻¹

lemma logDer (w : World) (d σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => Real.log (w.P x) + d / 2 * Real.log x) (dl w d σ) σ := by
  have h1 : HasDerivAt (fun x => Real.log (w.P x)) (w.P' σ / w.P σ) σ :=
    (w.P_deriv σ hσ).log (w.P_pos σ hσ).ne'
  have h2 : HasDerivAt (fun x => d / 2 * Real.log x) (d / 2 * σ⁻¹) σ :=
    (Real.hasDerivAt_log hσ.ne').const_mul (d / 2)
  exact h1.add h2

lemma key (w : World) (d σ : ℝ) (hσ : 0 < σ) :
    dl w d σ = (d - specDim w σ) / (2 * σ) := by
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have hs : σ ≠ 0 := hσ.ne'
  unfold dl specDim specDimOf
  first
    | (field_simp; ring)
    | field_simp
    | (rw [eq_div_iff (mul_ne_zero two_ne_zero hs)]; field_simp; ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw d hd2 hd4
  have hw' : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hw
  have hir : Filter.Tendsto (specDim w) Filter.atTop (nhds 4) := w.ir_four
  have hA : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < d ∧ σ ∈ Set.Ioi (0:ℝ) :=
    (hw'.eventually (gt_mem_nhds hd2)).and self_mem_nhdsWithin
  obtain ⟨a, ha, ha0⟩ := hA.exists
  have ha0' : (0:ℝ) < a := ha0
  have hB : ∀ᶠ σ in Filter.atTop, d < specDim w σ ∧ a < σ :=
    (hir.eventually (lt_mem_nhds hd4)).and (Filter.eventually_gt_atTop a)
  obtain ⟨b, hb, hab⟩ := hB.exists
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ => Real.log (w.P x) + d / 2 * Real.log x)
        (dl w d x) (Set.Icc a b) x := by
    intro x hx
    exact (logDer w d x (lt_of_lt_of_le ha0' hx.1)).hasDerivWithinAt
  have hfa : 0 < dl w d a := by
    rw [key w d a ha0']
    exact div_pos (by linarith) (by linarith)
  have hfb : dl w d b < 0 := by
    rw [key w d b (ha0'.trans hab)]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hab.le hderiv hfa hfb
  have hc0' : (0:ℝ) < c := ha0'.trans hc.1
  refine ⟨c, hc0', ?_⟩
  have hk : (d - specDim w c) / (2 * c) = 0 := by
    rw [← key w d c hc0']
    exact hc0
  rcases div_eq_zero_iff.mp hk with h | h
  · linarith
  · linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  obtain ⟨σ, hσ, h3⟩ := h 3 (by norm_num) (by norm_num)
  have h4 : specDim w2 σ = 4 := P2_eq σ hσ
  linarith
