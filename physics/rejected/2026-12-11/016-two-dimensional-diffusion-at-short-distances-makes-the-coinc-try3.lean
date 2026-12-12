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
open Filter Set

/-- Coincident-point propagator with ultraviolet cutoff `ε` (in diffusion time):
`G(ε) = ∫_ε^1 P(σ) dσ`, the heat-kernel form of the Green's function at zero separation. -/
def coincidentProp (w : World) (ε : ℝ) : ℝ := intervalIntegral w.P ε 1 MeasureTheory.volume

/-- The ultraviolet divergence of the coincident-point propagator is weaker than every
power of the cutoff: `ε^δ G(ε) → 0` as `ε → 0⁺` for every `δ > 0`. -/
def Result (w : World) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ε ^ δ * coincidentProp w ε) (nhdsWithin 0 (Ioi 0)) (nhds 0)

-- @@ Proof
open Filter Set

lemma tendsto_atBot_of_logderiv (g g' : ℝ → ℝ) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hg : ∀ σ, 0 < σ → σ < δ → HasDerivAt g (g' σ) σ)
    (hbd : ∀ σ, 0 < σ → σ < δ → c ≤ σ * g' σ) :
    Tendsto g (nhdsWithin 0 (Ioi 0)) atBot := by
  have hkd : ∀ σ, 0 < σ → σ < δ →
      HasDerivAt (fun y => g y - c * Real.log y) (g' σ - c * σ⁻¹) σ := fun σ h1 h2 =>
    (hg σ h1 h2).sub ((Real.hasDerivAt_log h1.ne').const_mul c)
  have hmono : MonotoneOn (fun y => g y - c * Real.log y) (Ioo 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun σ => g' σ - c * σ⁻¹)
      (convex_Ioo 0 δ) ?_ ?_ ?_
    · intro σ hσ
      exact (hkd σ hσ.1 hσ.2).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Ioo] at hσ
      exact (hkd σ hσ.1 hσ.2).hasDerivWithinAt
    · intro σ hσ
      rw [interior_Ioo] at hσ
      have hσ0 : 0 < σ := hσ.1
      have h1 := hbd σ hσ.1 hσ.2
      have e : σ⁻¹ * (σ * g' σ - c) = g' σ - c * σ⁻¹ := by
        first
          | (rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hσ0.ne', one_mul, mul_comm])
          | (field_simp)
          | (field_simp; ring)
      show 0 ≤ g' σ - c * σ⁻¹
      rw [← e]
      exact mul_nonneg (inv_nonneg.mpr hσ0.le) (by linarith)
  have hlog : Tendsto Real.log (nhdsWithin 0 (Ioi 0)) atBot := by
    first
      | exact Real.tendsto_log_nhdsGT_zero
      | exact Real.tendsto_log_nhdsWithin_zero_right
      | exact Real.tendsto_log_nhdsWithin_zero.mono_left
          (nhdsWithin_mono _ fun x (hx : (0:ℝ) < x) => hx.ne')
  have hlim : Tendsto (fun σ => (g (δ/2) - c * Real.log (δ/2)) + c * Real.log σ)
      (nhdsWithin 0 (Ioi 0)) atBot := by
    have h2 : Tendsto (fun σ => c * Real.log σ) (nhdsWithin 0 (Ioi 0)) atBot := by
      first
        | exact hlog.const_mul_atBot hc
        | exact Tendsto.const_mul_atBot hc hlog
    exact tendsto_const_nhds.add_atBot h2
  have hδ2 : (0:ℝ) < δ / 2 := half_pos hδ
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Ioi 0), σ ∈ Iio (δ/2) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ2)
  have hbound : ∀ᶠ σ in nhdsWithin (0:ℝ) (Ioi 0),
      g σ ≤ (g (δ/2) - c * Real.log (δ/2)) + c * Real.log σ := by
    filter_upwards [hev, eventually_mem_nhdsWithin] with σ h1 h2
    have h0 : (0:ℝ) < σ := h2
    have h1' : σ < δ/2 := h1
    have hm : g σ - c * Real.log σ ≤ g (δ/2) - c * Real.log (δ/2) :=
      hmono ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h1'.le
    linarith
  exact tendsto_atBot_mono' _ hbound hlim

lemma logderiv_id (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    σ * (a * σ⁻¹ + w.P' σ / w.P σ) = a - specDim w σ / 2 := by
  have h1 : σ ≠ 0 := hσ.ne'
  have h2 : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  unfold specDim specDimOf
  first
    | (rw [mul_add, ← mul_assoc, mul_comm σ a, mul_inv_cancel_right₀ h1]; ring)
    | (field_simp; ring)
    | field_simp

lemma deriv_g (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun y => a * Real.log y + Real.log (w.P y))
      (a * σ⁻¹ + w.P' σ / w.P σ) σ :=
  ((Real.hasDerivAt_log hσ.ne').const_mul a).add ((w.P_deriv σ hσ).log (w.P_pos σ hσ).ne')

lemma rpow_mul_P (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    σ ^ a * w.P σ = Real.exp (a * Real.log σ + Real.log (w.P σ)) := by
  rw [Real.exp_add, Real.exp_log (w.P_pos σ hσ), Real.rpow_def_of_pos hσ, mul_comm a]

lemma exists_delta (w : World) (hH : Hypothesis w) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ, 0 < σ → σ < δ → 2 - ε < specDim w σ ∧ specDim w σ < 2 + ε := by
  have hT : Tendsto (specDim w) (nhdsWithin 0 (Ioi 0)) (nhds 2) := hH
  have h1 : ∀ᶠ σ in nhdsWithin (0:ℝ) (Ioi 0), specDim w σ ∈ Ioo (2 - ε) (2 + ε) := by
    first
      | exact hT.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
      | exact hT (Ioo_mem_nhds (by linarith) (by linarith))
      | exact hT.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ'⟩ := h1
  refine ⟨δ, hδ, fun σ hσ hσδ => ?_⟩
  have hd : dist σ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    exact hσδ
  exact hδ' hd hσ

lemma uv_power (w : World) (hH : Hypothesis w) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun σ => σ ^ (1 + η) * w.P σ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδ, hd⟩ := exists_delta w hH η hη
  have hg : Tendsto (fun y => (1 + η) * Real.log y + Real.log (w.P y))
      (nhdsWithin 0 (Ioi 0)) atBot := by
    refine tendsto_atBot_of_logderiv _ (fun σ => (1 + η) * σ⁻¹ + w.P' σ / w.P σ) (η/2) δ
      (by linarith) hδ (fun σ h1 _ => deriv_g w (1 + η) σ h1) ?_
    intro σ h1 h2
    show η / 2 ≤ σ * ((1 + η) * σ⁻¹ + w.P' σ / w.P σ)
    rw [logderiv_id w (1 + η) σ h1]
    have := (hd σ h1 h2).2
    linarith
  refine (Real.tendsto_exp_atBot.comp hg).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with σ hσ
  exact (rpow_mul_P w (1 + η) σ hσ).symm

lemma P_intInt (w : World) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable w.P MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  exact (w.P_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Result
  intro δ hδ
  have hη : 0 < δ / 2 := by linarith
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Ioi 0), σ ^ (1 + δ/2) * w.P σ ∈ Iio (1:ℝ) := by
    first
      | exact (uv_power w hH (δ/2) hη).eventually_mem (Iio_mem_nhds (by norm_num))
      | exact (uv_power w hH (δ/2) hη) (Iio_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hrb⟩ := hev
  obtain ⟨r0, hr0def⟩ : ∃ r0 : ℝ, r0 = min (r / 2) (1 / 2) := ⟨_, rfl⟩
  have hr0pos : 0 < r0 := by rw [hr0def]; exact lt_min (by linarith) (by norm_num)
  have hr0r : r0 < r := by rw [hr0def]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr01 : r0 < 1 := by rw [hr0def]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hPb : ∀ σ, 0 < σ → σ ≤ r0 → w.P σ ≤ σ ^ (-(1 + δ/2)) := by
    intro σ hσ hσr
    have hd : dist σ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ]; linarith
    have hb : σ ^ (1 + δ/2) * w.P σ < 1 := hrb hd hσ
    have hs : 0 < σ ^ (1 + δ/2) := by
      first
        | exact Real.rpow_pos_of_pos hσ _
        | exact Real.rpow_pos hσ _
    rw [Real.rpow_neg hσ.le]
    calc w.P σ = (σ ^ (1 + δ/2))⁻¹ * (σ ^ (1 + δ/2) * w.P σ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ (σ ^ (1 + δ/2))⁻¹ * 1 := mul_le_mul_of_nonneg_left hb.le (inv_nonneg.mpr hs.le)
      _ = (σ ^ (1 + δ/2))⁻¹ := mul_one _
  have hK := P_intInt w hr0pos hr01.le
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = intervalIntegral w.P r0 1 MeasureTheory.volume :=
    ⟨_, rfl⟩
  have hupper : ∀ ε, 0 < ε → ε < r0 →
      ε ^ δ * coincidentProp w ε ≤ ε ^ (δ/2) / (δ/2) + K * ε ^ δ := by
    intro ε hε hεr
    have I1 := P_intInt w hε hεr.le
    have hsplit : coincidentProp w ε =
        intervalIntegral w.P ε r0 MeasureTheory.volume + K := by
      unfold coincidentProp
      rw [hKdef]
      exact (intervalIntegral.integral_add_adjacent_intervals I1 hK).symm
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + δ/2))) (uIcc ε r0) := by
      rw [uIcc_of_le hεr.le]
      intro x hx
      exact (Real.continuousAt_rpow_const x _
        (Or.inl (lt_of_lt_of_le hε hx.1).ne')).continuousWithinAt
    have hmono : intervalIntegral w.P ε r0 MeasureTheory.volume ≤
        intervalIntegral (fun x : ℝ => x ^ (-(1 + δ/2))) ε r0 MeasureTheory.volume := by
      apply intervalIntegral.integral_mono_on hεr.le I1 (hcont.intervalIntegrable)
      intro x hx
      exact hPb x (lt_of_lt_of_le hε hx.1) hx.2
    have hcalc : intervalIntegral (fun x : ℝ => x ^ (-(1 + δ/2))) ε r0 MeasureTheory.volume
        = (r0 ^ (-(δ/2)) - ε ^ (-(δ/2))) / (-(δ/2)) := by
      rw [integral_rpow]
      · have e : -(1 + δ/2) + 1 = -(δ/2) := by ring
        rw [e]
      · right
        refine ⟨fun h => by linarith, ?_⟩
        rw [uIcc_of_le hεr.le]
        intro h0
        linarith [h0.1]
    have hA : 0 < r0 ^ (-(δ/2)) := by
      first
        | exact Real.rpow_pos_of_pos hr0pos _
        | exact Real.rpow_pos hr0pos _
    have h3 : (r0 ^ (-(δ/2)) - ε ^ (-(δ/2))) / (-(δ/2))
        = ε ^ (-(δ/2)) / (δ/2) - r0 ^ (-(δ/2)) / (δ/2) := by
      first
        | ring
        | (field_simp; ring)
        | field_simp
    have h4 : 0 < r0 ^ (-(δ/2)) / (δ/2) := div_pos hA hη
    have hint : intervalIntegral w.P ε r0 MeasureTheory.volume ≤ ε ^ (-(δ/2)) / (δ/2) := by
      rw [hcalc, h3] at hmono
      linarith
    have hεδ : 0 ≤ ε ^ δ := by
      first
        | exact Real.rpow_nonneg hε.le _
        | exact Real.rpow_nonneg_of_nonneg hε.le _
    calc ε ^ δ * coincidentProp w ε
        = ε ^ δ * (intervalIntegral w.P ε r0 MeasureTheory.volume + K) := by rw [hsplit]
      _ ≤ ε ^ δ * (ε ^ (-(δ/2)) / (δ/2) + K) := by
          refine mul_le_mul_of_nonneg_left ?_ hεδ
          linarith
      _ = ε ^ (δ/2) / (δ/2) + K * ε ^ δ := by
          have e2 : δ + -(δ/2) = δ/2 := by ring
          rw [mul_add, ← mul_div_assoc, ← Real.rpow_add hε, e2]
          ring
  have hz : ∀ q : ℝ, 0 < q → Tendsto (fun x : ℝ => x ^ q) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro q hq
    have h' : Tendsto (fun x : ℝ => x ^ q) (nhds 0) (nhds ((0:ℝ) ^ q)) :=
      (Real.continuousAt_rpow_const 0 q (Or.inr (by first | exact hq.le | exact hq))).tendsto
    rw [Real.zero_rpow hq.ne'] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hU : Tendsto (fun ε : ℝ => ε ^ (δ/2) / (δ/2) + K * ε ^ δ)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have := ((hz (δ/2) hη).div_const (δ/2)).add ((hz δ hδ).const_mul K)
    rw [zero_div, mul_zero, add_zero] at this
    exact this
  have hlt : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), ε < r0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr0pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin, hlt] with ε hε hεr
    have hε0 : (0:ℝ) < ε := hε
    have hI : 0 ≤ coincidentProp w ε := by
      unfold coincidentProp
      exact intervalIntegral.integral_nonneg (by linarith)
        (fun u hu => (w.P_pos u (by linarith [hu.1])).le)
    have hεδ : 0 ≤ ε ^ δ := by
      first
        | exact Real.rpow_nonneg hε0.le _
        | exact Real.rpow_nonneg_of_nonneg hε0.le _
    exact mul_nonneg hεδ hI
  · filter_upwards [eventually_mem_nhdsWithin, hlt] with ε hε hεr
    exact hupper ε hε hεr

lemma w2_prop (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : coincidentProp w2 ε = ε⁻¹ - 1 := by
  unfold coincidentProp
  have hderiv : ∀ x ∈ uIcc ε 1, HasDerivAt (fun y : ℝ => -y⁻¹) (w2.P x) x := by
    intro x hx
    rw [uIcc_of_le hε1] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hε hx.1).ne'
    have h := (hasDerivAt_inv hx0).neg
    convert h using 1
    show (x * x)⁻¹ = -(-(x ^ 2)⁻¹)
    rw [neg_neg, sq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (P_intInt w2 hε hε1)]
  show -(1:ℝ)⁻¹ - -ε⁻¹ = ε⁻¹ - 1
  rw [inv_one]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have h1 := h 1 one_pos
  have h2 : Tendsto (fun ε : ℝ => ε ^ (1:ℝ) * coincidentProp w2 ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have : Tendsto (fun ε : ℝ => 1 - ε) (nhds 0) (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos : (0:ℝ) < 1))] with ε hε hε1
    have hε0 : (0:ℝ) < ε := hε
    have hε1' : ε < 1 := hε1
    show 1 - ε = ε ^ (1:ℝ) * coincidentProp w2 ε
    rw [w2_prop ε hε0 hε1'.le, Real.rpow_one, mul_sub, mul_inv_cancel₀ hε0.ne', mul_one]
  have := tendsto_nhds_unique h1 h2
  norm_num at this
