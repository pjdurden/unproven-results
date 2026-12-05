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
/-- Short-distance behaviour of the return probability: it diverges, but `σ² P(σ) → 0`,
i.e. strictly slower than the classical 4-dimensional law `P ∝ σ⁻²`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto w.P (nhdsWithin (0:ℝ) (Set.Ioi 0)) Filter.atTop ∧
  Filter.Tendsto (fun σ => σ ^ 2 * w.P σ) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0)

-- @@ Proof
lemma key_window (w : World) (h : Hypothesis w) :
    ∃ u > 0, ∀ σ ∈ Set.Ioo (0:ℝ) u, 1 < specDim w σ ∧ specDim w σ < 3 := by
  unfold Hypothesis at h
  have hm : Set.Ioo (1:ℝ) 3 ∈ nhds (2:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h1 : specDim w ⁻¹' Set.Ioo (1:ℝ) 3 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := h hm
  obtain ⟨v, hv, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hv
  refine ⟨ε, hε, fun σ hσ => ?_⟩
  have hb : σ ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ.1]
    exact hσ.2
  exact hsub ⟨hball hb, hσ.1⟩

lemma sP' (w : World) (σ : ℝ) (hσ : 0 < σ) :
    σ * w.P' σ = -(specDim w σ) * w.P σ / 2 := by
  have hP := (w.P_pos σ hσ).ne'
  unfold specDim specDimOf
  first
    | (field_simp; ring)
    | field_simp

lemma ev_Ioo (t : ℝ) (ht : 0 < t) :
    ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), σ ∈ Set.Ioo 0 t := by
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0:ℝ)) (Iio_mem_nhds ht)] with σ hσ
  exact ⟨hσ.1, hσ.2⟩

lemma g_mono (w : World) (u : ℝ)
    (hu : ∀ σ ∈ Set.Ioo (0:ℝ) u, 1 < specDim w σ ∧ specDim w σ < 3) :
    MonotoneOn (fun x => x ^ 3 * (w.P x) ^ 2) (Set.Ioo 0 u) := by
  have hd : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun x => x ^ 3 * (w.P x) ^ 2)
      (3 * σ ^ 2 * (w.P σ) ^ 2 + σ ^ 3 * (2 * w.P σ * w.P' σ)) σ := by
    intro σ hσ
    have hx : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
    have hP := w.P_deriv σ hσ
    convert (hx.pow 3).mul (hP.pow 2) using 1
    norm_num <;> ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 u)
    (f' := fun σ => 3 * σ ^ 2 * (w.P σ) ^ 2 + σ ^ 3 * (2 * w.P σ * w.P' σ)) ?_ ?_ ?_
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (hd x hx.1).hasDerivWithinAt
  · rw [interior_Ioo]
    intro x hx
    have hk := sP' w x hx.1
    have hb := hu x hx
    have e : 3 * x ^ 2 * (w.P x) ^ 2 + x ^ 3 * (2 * w.P x * w.P' x)
        = x ^ 2 * (w.P x) ^ 2 * (3 - specDim w x) := by
      have h' : x ^ 3 * (2 * w.P x * w.P' x) = 2 * x ^ 2 * w.P x * (x * w.P' x) := by ring
      rw [h', hk]
      ring
    show 0 ≤ 3 * x ^ 2 * (w.P x) ^ 2 + x ^ 3 * (2 * w.P x * w.P' x)
    rw [e]
    have h3 : (0:ℝ) ≤ 3 - specDim w x := by linarith [hb.2]
    exact mul_nonneg (by positivity) h3

lemma h_anti (w : World) (u : ℝ)
    (hu : ∀ σ ∈ Set.Ioo (0:ℝ) u, 1 < specDim w σ ∧ specDim w σ < 3) :
    AntitoneOn (fun x => x * (w.P x) ^ 2) (Set.Ioo 0 u) := by
  have hd : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun x => x * (w.P x) ^ 2)
      (1 * (w.P σ) ^ 2 + σ * (2 * w.P σ * w.P' σ)) σ := by
    intro σ hσ
    have hx : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
    have hP := w.P_deriv σ hσ
    convert hx.mul (hP.pow 2) using 1
    norm_num <;> ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 u)
    (f' := fun σ => 1 * (w.P σ) ^ 2 + σ * (2 * w.P σ * w.P' σ)) ?_ ?_ ?_
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (hd x hx.1).hasDerivWithinAt
  · rw [interior_Ioo]
    intro x hx
    have hk := sP' w x hx.1
    have hb := hu x hx
    have e : 1 * (w.P x) ^ 2 + x * (2 * w.P x * w.P' x)
        = (w.P x) ^ 2 * (1 - specDim w x) := by
      have h' : x * (2 * w.P x * w.P' x) = 2 * w.P x * (x * w.P' x) := by ring
      rw [h', hk]
      ring
    show 1 * (w.P x) ^ 2 + x * (2 * w.P x * w.P' x) ≤ 0
    rw [e]
    have h1 := mul_nonneg (sq_nonneg (w.P x)) (sub_nonneg.2 hb.1.le)
    nlinarith [h1]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨u, hu0, hu⟩ := key_window w h
  obtain ⟨s, hs0, hsu⟩ : ∃ s : ℝ, 0 < s ∧ s < u := ⟨u / 2, by linarith, by linarith⟩
  have hsD : s ∈ Set.Ioo (0:ℝ) u := ⟨hs0, hsu⟩
  have hmono := g_mono w u hu
  have hanti := h_anti w u hu
  have hPs := w.P_pos s hs0
  constructor
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨M, hbM, hM⟩ : ∃ M : ℝ, b ≤ M ∧ 0 < M :=
      ⟨max b 1, le_max_left _ _, lt_of_lt_of_le one_pos (le_max_right _ _)⟩
    have hc : 0 < s * w.P s ^ 2 := by positivity
    obtain ⟨t, ht0, hts, htc⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ t ≤ s * w.P s ^ 2 / M ^ 2 :=
      ⟨min s (s * w.P s ^ 2 / M ^ 2), lt_min hs0 (by positivity),
        min_le_left _ _, min_le_right _ _⟩
    filter_upwards [ev_Ioo t ht0] with σ hσ
    have hσD : σ ∈ Set.Ioo (0:ℝ) u := ⟨hσ.1, by linarith [hσ.2]⟩
    have hle : s * w.P s ^ 2 ≤ σ * w.P σ ^ 2 := hanti hσD hsD (by linarith [hσ.2])
    have hσM : σ * M ^ 2 < s * w.P s ^ 2 :=
      (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hσ.2 htc)
    have hP := w.P_pos σ hσ.1
    by_contra hcon
    push_neg at hcon
    have hPM : w.P σ ≤ M := by linarith
    have h1 : w.P σ ^ 2 ≤ M ^ 2 := by nlinarith [hPM, hP]
    have h2 : σ * w.P σ ^ 2 ≤ σ * M ^ 2 := mul_le_mul_of_nonneg_left h1 hσ.1.le
    linarith
  · have hsq : Filter.Tendsto (fun σ => (σ ^ 2 * w.P σ) ^ 2)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
      have hup : Filter.Tendsto (fun σ : ℝ => σ * (s ^ 3 * w.P s ^ 2))
          (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
        have h0 : Filter.Tendsto (fun σ : ℝ => σ * (s ^ 3 * w.P s ^ 2)) (nhds 0)
            (nhds (0 * (s ^ 3 * w.P s ^ 2))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards with σ
        exact sq_nonneg _
      · filter_upwards [ev_Ioo s hs0] with σ hσ
        have hσD : σ ∈ Set.Ioo (0:ℝ) u := ⟨hσ.1, by linarith [hσ.2]⟩
        have hle : σ ^ 3 * w.P σ ^ 2 ≤ s ^ 3 * w.P s ^ 2 := hmono hσD hsD hσ.2.le
        have e : (σ ^ 2 * w.P σ) ^ 2 = σ * (σ ^ 3 * w.P σ ^ 2) := by ring
        show (σ ^ 2 * w.P σ) ^ 2 ≤ σ * (s ^ 3 * w.P s ^ 2)
        rw [e]
        exact mul_le_mul_of_nonneg_left hle hσ.1.le
    have hr := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hr
    refine hr.congr' ?_
    filter_upwards [ev_Ioo s hs0] with σ hσ
    have hP := w.P_pos σ hσ.1
    have hσ0 := hσ.1
    show Real.sqrt ((σ ^ 2 * w.P σ) ^ 2) = σ ^ 2 * w.P σ
    exact Real.sqrt_sq (by positivity)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  have h1 : Filter.Tendsto (fun σ => σ ^ 2 * w2.P σ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h0 : σ ≠ 0 := (show (0:ℝ) < σ from hσ).ne'
    show (1:ℝ) = σ ^ 2 * (σ * σ)⁻¹
    rw [← sq, mul_inv_cancel₀ (pow_ne_zero 2 h0)]
  have := tendsto_nhds_unique h.2 h1
  norm_num at this
