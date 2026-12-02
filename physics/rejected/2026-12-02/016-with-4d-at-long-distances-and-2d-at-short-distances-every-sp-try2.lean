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
/-- The rescaled return probability `σ^(d/2) · P(σ)`. It is constant on flat
`d`-dimensional space; it rises where the effective dimension is below `d`
and falls where it is above `d`. -/
def rescaled (w : World) (d σ : ℝ) : ℝ := σ ^ (d / 2) * w.P σ

/-- Every effective dimension strictly between 2 and 4 is realized at some
diffusion scale, and at that scale the rescaled return probability
`σ^(d/2) P(σ)` attains its global maximum over all scales. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d ∧
    ∀ τ : ℝ, 0 < τ → rescaled w d τ ≤ rescaled w d σ

-- @@ Proof
lemma rescaled_hasDeriv (w : World) (d σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (rescaled w d)
      (σ ^ (d / 2) / σ * (w.P σ / 2) * (d - specDim w σ)) σ := by
  have hs : σ ≠ 0 := hσ.ne'
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have h1 : HasDerivAt (fun x : ℝ => x ^ (d / 2)) (d / 2 * σ ^ (d / 2 - 1)) σ :=
    Real.hasDerivAt_rpow_const (Or.inl hs)
  have h2 := h1.mul (w.P_deriv σ hσ)
  have hf : rescaled w d = fun y => y ^ (d / 2) * w.P y := rfl
  rw [hf]
  convert h2 using 1
  rw [Real.rpow_sub_one hs]
  unfold specDim specDimOf
  field_simp
  ring

lemma mono_of (w : World) (d a : ℝ)
    (h : ∀ σ : ℝ, 0 < σ → σ < a → specDim w σ < d) :
    MonotoneOn (rescaled w d) (Set.Ioo 0 a) := by
  have hD : interior (Set.Ioo (0:ℝ) a) = Set.Ioo 0 a := isOpen_Ioo.interior_eq
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 a)
  · intro x hx
    exact (rescaled_hasDeriv w d x hx.1).continuousAt.continuousWithinAt
  · rw [hD]
    intro x hx
    exact (rescaled_hasDeriv w d x hx.1).differentiableAt.differentiableWithinAt
  · rw [hD]
    intro x hx
    rw [(rescaled_hasDeriv w d x hx.1).deriv]
    have h1 : 0 < x ^ (d / 2) / x := div_pos (Real.rpow_pos_of_pos hx.1 _) hx.1
    have h2 : 0 < w.P x / 2 := half_pos (w.P_pos x hx.1)
    have h3 : 0 < d - specDim w x := by
      have := h x hx.1 hx.2
      linarith
    exact (mul_pos (mul_pos h1 h2) h3).le

lemma anti_of (w : World) (d b : ℝ) (hb : 0 ≤ b)
    (h : ∀ σ : ℝ, b < σ → d < specDim w σ) :
    AntitoneOn (rescaled w d) (Set.Ioi b) := by
  have hD : interior (Set.Ioi b) = Set.Ioi b := isOpen_Ioi.interior_eq
  have hpos : ∀ x ∈ Set.Ioi b, 0 < x := fun x hx =>
    lt_of_le_of_lt hb hx
  apply antitoneOn_of_deriv_nonpos (convex_Ioi b)
  · intro x hx
    exact (rescaled_hasDeriv w d x (hpos x hx)).continuousAt.continuousWithinAt
  · rw [hD]
    intro x hx
    exact (rescaled_hasDeriv w d x (hpos x hx)).differentiableAt.differentiableWithinAt
  · rw [hD]
    intro x hx
    have hx0 := hpos x hx
    rw [(rescaled_hasDeriv w d x hx0).deriv]
    have h1 : 0 < x ^ (d / 2) / x := div_pos (Real.rpow_pos_of_pos hx0 _) hx0
    have h2 : 0 < w.P x / 2 := half_pos (w.P_pos x hx0)
    have h3 : d - specDim w x < 0 := by
      have := h x hx
      linarith
    exact (mul_neg_of_pos_of_neg (mul_pos h1 h2) h3).le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw d hd2 hd4
  -- short distances: dimension below d
  have hUV : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < d :=
    hw.eventually (gt_mem_nhds hd2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hUV
  obtain ⟨a, ha, hsub⟩ := hUV
  have ha0 : (0:ℝ) < a := ha
  have hsub' : ∀ σ : ℝ, 0 < σ → σ < a → specDim w σ < d := by
    intro σ h1 h2
    have hdist : dist σ 0 < a := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h1]
      exact h2
    exact hsub hdist h1
  have hmono : MonotoneOn (rescaled w d) (Set.Ioo 0 a) :=
    mono_of w d a hsub'
  -- long distances: dimension above d
  have hIR : ∀ᶠ σ in Filter.atTop, d < specDim w σ :=
    w.ir_four.eventually (lt_mem_nhds hd4)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hIR
  obtain ⟨b0, hb0B, hb0a⟩ : ∃ b0 : ℝ, B ≤ b0 ∧ a / 2 ≤ b0 :=
    ⟨max B (a / 2), le_max_left _ _, le_max_right _ _⟩
  have ha' : 0 < a / 2 := half_pos ha0
  have hb0 : 0 ≤ b0 := by linarith
  have hanti : AntitoneOn (rescaled w d) (Set.Ioi b0) :=
    anti_of w d b0 hb0 (fun σ hσ => hB σ (by linarith))
  -- maximum on a compact window
  have hab : a / 2 ≤ b0 + 1 := by linarith
  have hcont : ContinuousOn (rescaled w d) (Set.Icc (a / 2) (b0 + 1)) := fun x hx =>
    (rescaled_hasDeriv w d x (lt_of_lt_of_le ha' hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  have hc0 : 0 < c := lt_of_lt_of_le ha' hc.1
  -- the window maximum is a global maximum
  have hglob : ∀ τ : ℝ, 0 < τ → rescaled w d τ ≤ rescaled w d c := by
    intro τ hτ
    rcases lt_or_ge τ (a / 2) with h1 | h1
    · have hm1 : τ ∈ Set.Ioo (0:ℝ) a := ⟨hτ, by linarith⟩
      have hm2 : a / 2 ∈ Set.Ioo (0:ℝ) a := ⟨ha', by linarith⟩
      calc rescaled w d τ ≤ rescaled w d (a / 2) := hmono hm1 hm2 h1.le
        _ ≤ rescaled w d c := isMaxOn_iff.mp hmax (a / 2) ⟨le_rfl, hab⟩
    rcases le_or_gt τ (b0 + 1) with h2 | h2
    · exact isMaxOn_iff.mp hmax τ ⟨h1, h2⟩
    · have hm1 : b0 + 1 ∈ Set.Ioi b0 := by
        show b0 < b0 + 1
        linarith
      have hm2 : τ ∈ Set.Ioi b0 := by
        show b0 < τ
        linarith
      calc rescaled w d τ ≤ rescaled w d (b0 + 1) := hanti hm1 hm2 h2.le
        _ ≤ rescaled w d c := isMaxOn_iff.mp hmax (b0 + 1) ⟨hab, le_rfl⟩
  -- Fermat at the interior maximum
  have hloc : IsLocalMax (rescaled w d) c :=
    Filter.eventually_of_mem (Ioi_mem_nhds hc0) (fun τ hτ => hglob τ hτ)
  have hder := hloc.hasDerivAt_eq_zero (rescaled_hasDeriv w d c hc0)
  have hne : c ^ (d / 2) / c * (w.P c / 2) ≠ 0 :=
    (mul_pos (div_pos (Real.rpow_pos_of_pos hc0 _) hc0) (half_pos (w.P_pos c hc0))).ne'
  have hz := (mul_eq_zero.mp hder).resolve_left hne
  exact ⟨c, hc0, by linarith, hglob⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  obtain ⟨σ, hσ, hd, -⟩ := h 3 (by norm_num) (by norm_num)
  have h4 : specDim w2 σ = 4 := P2_eq σ hσ
  linarith
