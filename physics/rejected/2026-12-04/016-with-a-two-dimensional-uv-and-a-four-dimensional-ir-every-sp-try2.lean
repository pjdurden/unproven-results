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
/-- Every effective dimension strictly between the UV value 2 and the IR value 4
is realised exactly at some positive diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c

-- @@ Proof
lemma logDeriv_identity (P P' : ℝ → ℝ) (c x : ℝ) (hx : 0 < x) :
    x * (P' x / P x + c / 2 * x⁻¹) = (c - specDimOf P P' x) / 2 := by
  have hx0 : x ≠ 0 := hx.ne'
  have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  unfold specDimOf
  rw [show x * (P' x / P x + c / 2 * x⁻¹) = x * P' x * (P x)⁻¹ + c / 2 * (x * x⁻¹) by ring, e]
  ring

lemma deriv_pos_of_lt (P P' : ℝ → ℝ) (c x : ℝ) (hx : 0 < x)
    (h : specDimOf P P' x < c) : 0 < P' x / P x + c / 2 * x⁻¹ := by
  have e := logDeriv_identity P P' c x hx
  have h1 : 0 < x * (P' x / P x + c / 2 * x⁻¹) := by rw [e]; linarith
  by_contra hn
  have hn' : P' x / P x + c / 2 * x⁻¹ ≤ 0 := not_lt.mp hn
  have h2 : x * (P' x / P x + c / 2 * x⁻¹) ≤ x * 0 := mul_le_mul_of_nonneg_left hn' hx.le
  rw [mul_zero] at h2
  linarith

lemma deriv_neg_of_gt (P P' : ℝ → ℝ) (c x : ℝ) (hx : 0 < x)
    (h : c < specDimOf P P' x) : P' x / P x + c / 2 * x⁻¹ < 0 := by
  have e := logDeriv_identity P P' c x hx
  have h1 : x * (P' x / P x + c / 2 * x⁻¹) < 0 := by rw [e]; linarith
  by_contra hn
  have hn' : 0 ≤ P' x / P x + c / 2 * x⁻¹ := not_lt.mp hn
  have h2 : x * 0 ≤ x * (P' x / P x + c / 2 * x⁻¹) := mul_le_mul_of_nonneg_left hn' hx.le
  rw [mul_zero] at h2
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h c hc2 hc4
  have h' : Filter.Tendsto (specDimOf w.P w.P') (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  have e1 : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), specDimOf w.P w.P' x ∈ Set.Iio c :=
    h'.eventually (Iio_mem_nhds hc2)
  have e2 : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), x ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨a, ha1, ha2⟩ := (e1.and e2).exists
  have haP : specDimOf w.P w.P' a < c := ha1
  have ha0 : (0:ℝ) < a := ha2
  have e3 : ∀ᶠ x in Filter.atTop, specDimOf w.P w.P' x ∈ Set.Ioi c :=
    w.ir_four.eventually (Ioi_mem_nhds hc4)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 e3
  obtain ⟨b, hbN, hab⟩ : ∃ b : ℝ, N ≤ b ∧ a < b :=
    ⟨max N (a + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)⟩
  have hbP : c < specDimOf w.P w.P' b := hN b hbN
  have hb0 : (0:ℝ) < b := ha0.trans hab
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun y => Real.log (w.P y) + c / 2 * Real.log y)
        ((fun x => w.P' x / w.P x + c / 2 * x⁻¹) x) (Set.Icc a b) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have h1 : HasDerivAt (fun y => Real.log (w.P y)) (w.P' x / w.P x) x :=
      (w.P_deriv x hx0).log (w.P_pos x hx0).ne'
    have h2 : HasDerivAt (fun y => c / 2 * Real.log y) (c / 2 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').const_mul (c / 2)
    exact (h1.add h2).hasDerivWithinAt
  have hpa : (0:ℝ) < (fun x => w.P' x / w.P x + c / 2 * x⁻¹) a :=
    deriv_pos_of_lt w.P w.P' c a ha0 haP
  have hnb : (fun x => w.P' x / w.P x + c / 2 * x⁻¹) b < 0 :=
    deriv_neg_of_gt w.P w.P' c b hb0 hbP
  obtain ⟨σ, hσ, hσ0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hab.le hderiv hpa hnb
  have hσ0' : w.P' σ / w.P σ + c / 2 * σ⁻¹ = 0 := hσ0
  have hσpos : 0 < σ := ha0.trans hσ.1
  refine ⟨σ, hσpos, ?_⟩
  have e := logDeriv_identity w.P w.P' c σ hσpos
  rw [hσ0', mul_zero] at e
  show specDimOf w.P w.P' σ = c
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  obtain ⟨σ, hσ, heq⟩ := h 3 (by norm_num) (by norm_num)
  have h3 : specDimOf P2 P2' σ = 3 := heq
  rw [P2_eq σ hσ] at h3
  norm_num at h3
