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
/-- The short-time return probability scales exactly like `σ^(-1)` up to sub-power
corrections: suppressed by every `σ^a` with `a > 1`, and enhanced against every `σ^a`
with `a < 1`. -/
def Result (w : World) : Prop :=
  (∀ a : ℝ, 1 < a →
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ a : ℝ, a < 1 →
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)

-- @@ Proof
def logH (w : World) (b : ℝ) (σ : ℝ) : ℝ := Real.log (w.P σ) + b * Real.log σ

lemma logH_hasDeriv (w : World) (b σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (logH w b) (w.P' σ / w.P σ + b * σ⁻¹) σ := by
  have h1 : HasDerivAt (fun y => Real.log (w.P y)) (w.P' σ / w.P σ) σ :=
    (w.P_deriv σ hσ).log (w.P_pos σ hσ).ne'
  have h2 : HasDerivAt (fun y => b * Real.log y) (b * σ⁻¹) σ :=
    (Real.hasDerivAt_log hσ.ne').const_mul b
  exact h1.add h2

lemma logH_deriv_eq (w : World) (b σ : ℝ) (hσ : 0 < σ) :
    w.P' σ / w.P σ + b * σ⁻¹ = (2 * b - specDim w σ) / (2 * σ) := by
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have hs : σ ≠ 0 := hσ.ne'
  unfold specDim specDimOf
  first
    | (field_simp; ring)
    | field_simp
    | (rw [eq_div_iff (by positivity : (2:ℝ) * σ ≠ 0)]
       have e1 : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hs
       linear_combination (2 * b) * e1)

lemma logH_mono (w : World) (b s0 : ℝ)
    (h : ∀ σ ∈ Set.Ioo 0 s0, specDim w σ ≤ 2 * b) :
    MonotoneOn (logH w b) (Set.Ioo 0 s0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 s0)
  · intro x hx
    exact (logH_hasDeriv w b x hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (logH_hasDeriv w b x hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(logH_hasDeriv w b x hx.1).deriv, logH_deriv_eq w b x hx.1]
    apply div_nonneg
    · linarith [h x hx]
    · linarith [hx.1]

lemma logH_anti (w : World) (b s0 : ℝ)
    (h : ∀ σ ∈ Set.Ioo 0 s0, 2 * b ≤ specDim w σ) :
    AntitoneOn (logH w b) (Set.Ioo 0 s0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 s0)
  · intro x hx
    exact (logH_hasDeriv w b x hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (logH_hasDeriv w b x hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(logH_hasDeriv w b x hx.1).deriv, logH_deriv_eq w b x hx.1]
    have e : (2 * b - specDim w x) / (2 * x) = -((specDim w x - 2 * b) / (2 * x)) := by ring
    rw [e]
    exact neg_nonpos.mpr (div_nonneg (by linarith [h x hx]) (by linarith [hx.1]))

lemma eventually_Ioo {p : ℝ → Prop}
    (hp : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), p σ) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ σ ∈ Set.Ioo 0 s0, p σ := by
  have hm : {σ | p σ} ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := hp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hm
  refine ⟨ε, hε, fun σ hσ => ?_⟩
  have hmem : σ ∈ Metric.ball (0:ℝ) ε ∩ Set.Ioi 0 := by
    refine ⟨?_, hσ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ.1]
    exact hσ.2
  exact hsub hmem

lemma ev_lt {f : ℝ → ℝ} {l : Filter ℝ} {c d : ℝ}
    (h : Filter.Tendsto f l (nhds c)) (hcd : c < d) : ∀ᶠ x in l, f x < d := by
  first
    | exact h.eventually (eventually_lt_nhds hcd)
    | exact h (Iio_mem_nhds hcd)
    | exact h.eventually (gt_mem_nhds hcd)

lemma ev_gt {f : ℝ → ℝ} {l : Filter ℝ} {c d : ℝ}
    (h : Filter.Tendsto f l (nhds c)) (hcd : d < c) : ∀ᶠ x in l, d < f x := by
  first
    | exact h.eventually (eventually_gt_nhds hcd)
    | exact h (Ioi_mem_nhds hcd)
    | exact h.eventually (lt_mem_nhds hcd)

lemma log_tendsto_atBot :
    Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos B))] with x hx1 hx2
  have hx : (0:ℝ) < x := hx1
  have hlt : Real.log x < B := by
    rw [Real.log_lt_iff_lt_exp hx]
    exact hx2
  exact hlt.le

lemma neg_log_tendsto_atTop :
    Filter.Tendsto (fun σ : ℝ => -Real.log σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.tendsto_atBot.mp log_tendsto_atBot (-B)] with x hx
  linarith

lemma atBot_const_mul {f : ℝ → ℝ} {l : Filter ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Filter.Tendsto f l Filter.atBot) :
    Filter.Tendsto (fun x => r * f x) l Filter.atBot := by
  rw [Filter.tendsto_atBot] at hf ⊢
  intro B
  filter_upwards [hf (B / r)] with x hx
  have h2 : f x * r ≤ B := by
    first
      | exact (le_div_iff₀ hr).mp hx
      | exact (le_div_iff hr).mp hx
  linarith

lemma atTop_const_mul {f : ℝ → ℝ} {l : Filter ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Filter.Tendsto f l Filter.atTop) :
    Filter.Tendsto (fun x => r * f x) l Filter.atTop := by
  rw [Filter.tendsto_atTop] at hf ⊢
  intro B
  filter_upwards [hf (B / r)] with x hx
  have h2 : B ≤ f x * r := by
    first
      | exact (div_le_iff₀ hr).mp hx
      | exact (div_le_iff hr).mp hx
  linarith

lemma atBot_add_const {f : ℝ → ℝ} {l : Filter ℝ} (C : ℝ)
    (hf : Filter.Tendsto f l Filter.atBot) :
    Filter.Tendsto (fun x => f x + C) l Filter.atBot := by
  rw [Filter.tendsto_atBot] at hf ⊢
  intro B
  filter_upwards [hf (B - C)] with x hx
  linarith

lemma atTop_add_const {f : ℝ → ℝ} {l : Filter ℝ} (C : ℝ)
    (hf : Filter.Tendsto f l Filter.atTop) :
    Filter.Tendsto (fun x => f x + C) l Filter.atTop := by
  rw [Filter.tendsto_atTop] at hf ⊢
  intro B
  filter_upwards [hf (B - C)] with x hx
  linarith

lemma exp_form (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    Real.exp (Real.log (w.P σ) + a * Real.log σ) = σ ^ a * w.P σ := by
  rw [Real.rpow_def_of_pos hσ, Real.exp_add, Real.exp_log (w.P_pos σ hσ),
    mul_comm (Real.log σ) a]
  ring

lemma part_lo (w : World) (hyp : Hypothesis w) (a : ℝ) (ha : 1 < a) :
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hyp
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < a + 1 :=
    ev_lt h (by linarith)
  obtain ⟨s0, hs0, hs⟩ := eventually_Ioo hev
  have hmono : MonotoneOn (logH w ((a + 1) / 2)) (Set.Ioo 0 s0) :=
    logH_mono w ((a + 1) / 2) s0 (fun σ hσ => by
      have := hs σ hσ
      linarith)
  have hbound : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      Real.log (w.P σ) + a * Real.log σ ≤
        (a - (a + 1) / 2) * Real.log σ + logH w ((a + 1) / 2) (s0 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < s0 / 2 by linarith))]
      with σ h1 h2
    have hσ : (0:ℝ) < σ := h1
    have hσ2 : σ < s0 / 2 := h2
    have hle : logH w ((a + 1) / 2) σ ≤ logH w ((a + 1) / 2) (s0 / 2) :=
      hmono ⟨hσ, by linarith⟩ ⟨by linarith, by linarith⟩ hσ2.le
    unfold logH at hle ⊢
    linarith
  have hR : Filter.Tendsto
      (fun σ : ℝ => (a - (a + 1) / 2) * Real.log σ + logH w ((a + 1) / 2) (s0 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    atBot_add_const _ (atBot_const_mul (by linarith) log_tendsto_atBot)
  have hL : Filter.Tendsto (fun σ : ℝ => Real.log (w.P σ) + a * Real.log σ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_atBot_mono' _ hbound hR
  refine (Real.tendsto_exp_atBot.comp hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ h1
  have hσ : (0:ℝ) < σ := h1
  exact exp_form w a σ hσ

lemma part_hi (w : World) (hyp : Hypothesis w) (a : ℝ) (ha : a < 1) :
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hyp
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), a + 1 < specDim w σ :=
    ev_gt h (by linarith)
  obtain ⟨s0, hs0, hs⟩ := eventually_Ioo hev
  have hanti : AntitoneOn (logH w ((a + 1) / 2)) (Set.Ioo 0 s0) :=
    logH_anti w ((a + 1) / 2) s0 (fun σ hσ => by
      have := hs σ hσ
      linarith)
  have hbound : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      ((a + 1) / 2 - a) * (-Real.log σ) + logH w ((a + 1) / 2) (s0 / 2) ≤
        Real.log (w.P σ) + a * Real.log σ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < s0 / 2 by linarith))]
      with σ h1 h2
    have hσ : (0:ℝ) < σ := h1
    have hσ2 : σ < s0 / 2 := h2
    have hle : logH w ((a + 1) / 2) (s0 / 2) ≤ logH w ((a + 1) / 2) σ :=
      hanti ⟨hσ, by linarith⟩ ⟨by linarith, by linarith⟩ hσ2.le
    unfold logH at hle ⊢
    linarith
  have hR : Filter.Tendsto
      (fun σ : ℝ => ((a + 1) / 2 - a) * (-Real.log σ) + logH w ((a + 1) / 2) (s0 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    atTop_add_const _ (atTop_const_mul (by linarith) neg_log_tendsto_atTop)
  have hL : Filter.Tendsto (fun σ : ℝ => Real.log (w.P σ) + a * Real.log σ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_atTop_mono' _ hbound hR
  refine (Real.tendsto_exp_atTop.comp hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ h1
  have hσ : (0:ℝ) < σ := h1
  exact exp_form w a σ hσ

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp
  unfold Result
  exact ⟨fun a ha => part_lo w hyp a ha, fun a ha => part_hi w hyp a ha⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Result at h
  have h0 := h.1 2 (by norm_num)
  have h1 : Filter.Tendsto (fun σ : ℝ => σ ^ (2:ℝ) * w2.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (0:ℝ) < σ := hσ
    show (1:ℝ) = σ ^ (2:ℝ) * P2 σ
    rw [Real.rpow_two, sq]
    unfold P2
    exact (mul_inv_cancel₀ (mul_pos hσ' hσ').ne').symm
  have := tendsto_nhds_unique h0 h1
  norm_num at this
