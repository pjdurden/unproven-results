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
/-- Uniform heat-kernel bound of dimension `d`: one constant `C` with
`P σ ≤ C σ^(-d/2)` at every diffusion time, written as `P σ * σ^(d/2) ≤ C`. -/
def HeatBound (w : World) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → w.P σ * σ ^ (d / 2) ≤ C

/-- The dimensions admitting a uniform heat-kernel bound form the window between 2 and 4:
every `d ∈ (2,4)` admits one, no `d < 2` and no `d > 4` does. -/
def Result (w : World) : Prop :=
  (∀ d : ℝ, 2 < d → d < 4 → HeatBound w d) ∧
  (∀ d : ℝ, d < 2 → ¬ HeatBound w d) ∧
  (∀ d : ℝ, 4 < d → ¬ HeatBound w d)

-- @@ Proof
/-- `log (σ^a P σ)`. -/
def logScaled (w : World) (a σ : ℝ) : ℝ := a * Real.log σ + Real.log (w.P σ)

lemma logScaled_exp (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    w.P σ * σ ^ a = Real.exp (logScaled w a σ) := by
  unfold logScaled
  rw [Real.exp_add, Real.exp_log (w.P_pos σ hσ), Real.rpow_def_of_pos hσ,
    mul_comm (Real.log σ) a]
  ring

lemma logScaled_shift (w : World) (a b σ : ℝ) :
    logScaled w a σ = logScaled w b σ + (a - b) * Real.log σ := by
  unfold logScaled
  ring

lemma logScaled_deriv (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (logScaled w a) ((a - specDim w σ / 2) / σ) σ := by
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have hs : σ ≠ 0 := hσ.ne'
  have h1 : HasDerivAt (fun s => a * Real.log s) (a * σ⁻¹) σ :=
    (Real.hasDerivAt_log hs).const_mul a
  have h2 : HasDerivAt (fun s => Real.log (w.P s)) (w.P' σ / w.P σ) σ :=
    (w.P_deriv σ hσ).log hP
  have h3 : HasDerivAt (fun s => a * Real.log s + Real.log (w.P s))
      (a * σ⁻¹ + w.P' σ / w.P σ) σ := h1.add h2
  have heq : a * σ⁻¹ + w.P' σ / w.P σ = (a - specDim w σ / 2) / σ := by
    unfold specDim specDimOf
    first
      | (field_simp; ring)
      | field_simp
      | (rw [eq_div_iff hs]; field_simp; ring)
  rw [heq] at h3
  exact h3

lemma mono_near (w : World) (a δ : ℝ)
    (hnear : ∀ σ, 0 < σ → σ < δ → specDim w σ < 2 * a) :
    MonotoneOn (logScaled w a) (Set.Ioc 0 δ) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 δ)
    (f' := fun σ => (a - specDim w σ / 2) / σ)
  · intro x hx
    exact (logScaled_deriv w a x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (logScaled_deriv w a x hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have h := hnear x hx.1 hx.2
    show 0 ≤ (a - specDim w x / 2) / x
    exact div_nonneg (by linarith) hx.1.le

lemma anti_near (w : World) (a δ : ℝ)
    (hnear : ∀ σ, 0 < σ → σ < δ → 2 * a < specDim w σ) :
    AntitoneOn (logScaled w a) (Set.Ioc 0 δ) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 δ)
    (f' := fun σ => (a - specDim w σ / 2) / σ)
  · intro x hx
    exact (logScaled_deriv w a x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (logScaled_deriv w a x hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have h := hnear x hx.1 hx.2
    show (a - specDim w x / 2) / x ≤ 0
    have e : (a - specDim w x / 2) / x = -((specDim w x / 2 - a) / x) := by ring
    rw [e]
    exact neg_nonpos.mpr (div_nonneg (by linarith) hx.1.le)

lemma mono_far (w : World) (a M : ℝ) (hM : 0 < M)
    (hfar : ∀ σ, M < σ → specDim w σ < 2 * a) :
    MonotoneOn (logScaled w a) (Set.Ici M) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici M)
    (f' := fun σ => (a - specDim w σ / 2) / σ)
  · intro x hx
    exact (logScaled_deriv w a x (lt_of_lt_of_le hM hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (logScaled_deriv w a x (lt_trans hM hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h := hfar x hx
    show 0 ≤ (a - specDim w x / 2) / x
    exact div_nonneg (by linarith) (lt_trans hM hx).le

lemma anti_far (w : World) (a M : ℝ) (hM : 0 < M)
    (hfar : ∀ σ, M < σ → 2 * a < specDim w σ) :
    AntitoneOn (logScaled w a) (Set.Ici M) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici M)
    (f' := fun σ => (a - specDim w σ / 2) / σ)
  · intro x hx
    exact (logScaled_deriv w a x (lt_of_lt_of_le hM hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (logScaled_deriv w a x (lt_trans hM hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h := hfar x hx
    show (a - specDim w x / 2) / x ≤ 0
    have e : (a - specDim w x / 2) / x = -((specDim w x / 2 - a) / x) := by ring
    rw [e]
    exact neg_nonpos.mpr (div_nonneg (by linarith) (lt_trans hM hx).le)

lemma near_lt (w : World) (L b : ℝ)
    (hT : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) (hb : L < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → specDim w σ < b := by
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < b :=
    hT.eventually (gt_mem_nhds hb)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun σ h1 h2 => ?_⟩
  have hd : dist σ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos h1]
    exact h2
  exact hball hd h1

lemma near_gt (w : World) (L b : ℝ)
    (hT : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) (hb : b < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → b < specDim w σ := by
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), b < specDim w σ :=
    hT.eventually (lt_mem_nhds hb)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun σ h1 h2 => ?_⟩
  have hd : dist σ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos h1]
    exact h2
  exact hball hd h1

lemma far_gt (w : World) (b : ℝ) (hb : b < 4) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, M ≤ σ → b < specDim w σ := by
  have hev : ∀ᶠ σ in Filter.atTop, b < specDim w σ := w.ir_four.eventually (lt_mem_nhds hb)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun σ hσ => hM σ (le_trans (le_max_left _ _) hσ)⟩

lemma far_lt (w : World) (b : ℝ) (hb : 4 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, M ≤ σ → specDim w σ < b := by
  have hev : ∀ᶠ σ in Filter.atTop, specDim w σ < b := w.ir_four.eventually (gt_mem_nhds hb)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun σ hσ => hM σ (le_trans (le_max_left _ _) hσ)⟩

lemma bound_of (w : World) (a δ M : ℝ) (hδ : 0 < δ) (hδM : δ ≤ M)
    (hnear : ∀ σ, 0 < σ → σ < δ → specDim w σ < 2 * a)
    (hfar : ∀ σ, M ≤ σ → 2 * a < specDim w σ) :
    ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → logScaled w a σ ≤ C := by
  have hM : 0 < M := lt_of_lt_of_le hδ hδM
  have hmono := mono_near w a δ hnear
  have hanti := anti_far w a M hM (fun σ hσ => hfar σ hσ.le)
  have hcont : ContinuousOn (logScaled w a) (Set.Icc δ M) := fun x hx =>
    (logScaled_deriv w a x (lt_of_lt_of_le hδ hx.1)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hCI : ∀ x ∈ Set.Icc δ M, logScaled w a x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  refine ⟨C, fun σ hσ => ?_⟩
  rcases le_or_gt σ δ with h1 | h1
  · exact le_trans (hmono ⟨hσ, h1⟩ ⟨hδ, le_refl δ⟩ h1) (hCI δ ⟨le_refl δ, hδM⟩)
  · rcases le_or_gt σ M with h2 | h2
    · exact hCI σ ⟨h1.le, h2⟩
    · exact le_trans (hanti (Set.mem_Ici.mpr (le_refl M)) (Set.mem_Ici.mpr h2.le) h2.le)
        (hCI M ⟨hδM, le_refl M⟩)

lemma unb_near_of (w : World) (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (hnear : ∀ σ, 0 < σ → σ < δ → 2 * b < specDim w σ) (C : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ C < logScaled w a σ := by
  have hanti := anti_near w b δ hnear
  have hba : 0 < b - a := by linarith
  have hne : b - a ≠ 0 := hba.ne'
  have hne' : b ≠ a := hab.ne'
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C - logScaled w b δ) / (b - a) := ⟨_, rfl⟩
  have hq' : (b - a) * q = C - logScaled w b δ := by
    rw [hq]
    first
      | (field_simp; ring)
      | field_simp
      | exact mul_div_cancel₀ _ hne
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |q| + |Real.log δ| + 1 := ⟨_, rfl⟩
  have hq1 := le_abs_self q
  have hq2 := abs_nonneg q
  have hl1 := neg_abs_le (Real.log δ)
  have hl2 := abs_nonneg (Real.log δ)
  have hσδ : Real.exp (-K) ≤ δ := by
    calc Real.exp (-K) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  have hmon : logScaled w b δ ≤ logScaled w b (Real.exp (-K)) :=
    hanti ⟨Real.exp_pos _, hσδ⟩ ⟨hδ, le_refl δ⟩ hσδ
  refine ⟨Real.exp (-K), Real.exp_pos _, ?_⟩
  rw [logScaled_shift w a b, Real.log_exp]
  have hprod : 0 ≤ (b - a) * (K - q - 1) := mul_nonneg hba.le (by linarith)
  nlinarith [hprod, hq', hmon, hba]

lemma unb_far_of (w : World) (a b M : ℝ) (hba : b < a) (hM : 0 < M)
    (hfar : ∀ σ, M ≤ σ → specDim w σ < 2 * b) (C : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ C < logScaled w a σ := by
  have hmono := mono_far w b M hM (fun σ hσ => hfar σ hσ.le)
  have hab : 0 < a - b := by linarith
  have hne : a - b ≠ 0 := hab.ne'
  have hne' : a ≠ b := hba.ne'
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C - logScaled w b M) / (a - b) := ⟨_, rfl⟩
  have hq' : (a - b) * q = C - logScaled w b M := by
    rw [hq]
    first
      | (field_simp; ring)
      | field_simp
      | exact mul_div_cancel₀ _ hne
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |q| + |Real.log M| + 1 := ⟨_, rfl⟩
  have hq1 := le_abs_self q
  have hq2 := abs_nonneg q
  have hl1 := le_abs_self (Real.log M)
  have hl2 := abs_nonneg (Real.log M)
  have hMσ : M ≤ Real.exp K := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM).symm
      _ ≤ Real.exp K := Real.exp_le_exp.mpr (by linarith)
  have hmon : logScaled w b M ≤ logScaled w b (Real.exp K) :=
    hmono (Set.mem_Ici.mpr (le_refl M)) (Set.mem_Ici.mpr hMσ) hMσ
  refine ⟨Real.exp K, Real.exp_pos _, ?_⟩
  rw [logScaled_shift w a b, Real.log_exp]
  have hprod : 0 ≤ (a - b) * (K - q - 1) := mul_nonneg hab.le (by linarith)
  nlinarith [hprod, hq', hmon, hab]

lemma heat_of_log (w : World) (d : ℝ)
    (h : ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → logScaled w (d / 2) σ ≤ C) : HeatBound w d := by
  obtain ⟨C, hC⟩ := h
  unfold HeatBound
  refine ⟨Real.exp C, fun σ hσ => ?_⟩
  rw [logScaled_exp w (d / 2) σ hσ]
  exact Real.exp_le_exp.mpr (hC σ hσ)

lemma not_heat_of_unb (w : World) (d : ℝ)
    (h : ∀ C : ℝ, ∃ σ : ℝ, 0 < σ ∧ C < logScaled w (d / 2) σ) : ¬ HeatBound w d := by
  unfold HeatBound
  rintro ⟨C, hC⟩
  obtain ⟨σ, hσ, hlt⟩ := h (Real.log (|C| + 1))
  have h1 := hC σ hσ
  rw [logScaled_exp w (d / 2) σ hσ] at h1
  have hpos : (0:ℝ) < |C| + 1 := by positivity
  have h2 : |C| + 1 < Real.exp (logScaled w (d / 2) σ) := by
    calc |C| + 1 = Real.exp (Real.log (|C| + 1)) := (Real.exp_log hpos).symm
      _ < Real.exp (logScaled w (d / 2) σ) := Real.exp_lt_exp.mpr hlt
  have h3 := le_abs_self C
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hT : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hH
  unfold Result
  refine ⟨fun d hd2 hd4 => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨δ, hδ, hnear⟩ := near_lt w 2 (2 * (d / 2)) hT (by linarith)
    obtain ⟨M0, hM0, hfar⟩ := far_gt w (2 * (d / 2)) (by linarith)
    exact heat_of_log w d (bound_of w (d / 2) δ (max M0 δ) hδ (le_max_right _ _) hnear
      (fun σ hσ => hfar σ (le_trans (le_max_left _ _) hσ)))
  · obtain ⟨δ, hδ, hnear⟩ := near_gt w 2 (2 * ((d / 2 + 1) / 2)) hT (by linarith)
    exact not_heat_of_unb w d
      (unb_near_of w (d / 2) ((d / 2 + 1) / 2) δ (by linarith) hδ hnear)
  · obtain ⟨M, hM, hfar⟩ := far_lt w (2 * ((d / 2 + 2) / 2)) (by linarith)
    exact not_heat_of_unb w d
      (unb_far_of w (d / 2) ((d / 2 + 2) / 2) M (by linarith) hM hfar)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun hR => ?_⟩
  unfold Result at hR
  obtain ⟨h1, -, -⟩ := hR
  have hnear : ∀ σ : ℝ, 0 < σ → σ < 1 → 2 * (7 / 4 : ℝ) < specDim w2 σ := by
    intro σ hσ _
    have h4 : specDim w2 σ = 4 := P2_eq σ hσ
    rw [h4]
    norm_num
  exact not_heat_of_unb w2 3
    (unb_near_of w2 (3 / 2) (7 / 4) 1 (by norm_num) one_pos hnear)
    (h1 3 (by norm_num) (by norm_num))

/-- Partial converse: if the short-distance spectral dimension has a limit and the
window of uniform heat-kernel bounds is `(2,4)` up to endpoints, that limit is 2. -/
theorem limit_is_two (w : World) (hR : Result w)
    (hlim : ∃ L : ℝ, Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Hypothesis w := by
  obtain ⟨L, hL⟩ := hlim
  unfold Result at hR
  obtain ⟨hR1, hR2, -⟩ := hR
  rcases lt_trichotomy L 2 with h | h | h
  · exfalso
    obtain ⟨δ, hδ, hnear⟩ := near_lt w L (2 * (((L + 2) / 2) / 2)) hL (by linarith)
    obtain ⟨M0, hM0, hfar⟩ := far_gt w (2 * (((L + 2) / 2) / 2)) (by linarith)
    exact hR2 ((L + 2) / 2) (by linarith) (heat_of_log w ((L + 2) / 2)
      (bound_of w (((L + 2) / 2) / 2) δ (max M0 δ) hδ (le_max_right _ _) hnear
        (fun σ hσ => hfar σ (le_trans (le_max_left _ _) hσ))))
  · rw [h] at hL
    exact hL
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 + min (L - 2) 1 / 2 := ⟨_, rfl⟩
    have hm1 : min (L - 2) 1 ≤ L - 2 := min_le_left _ _
    have hm2 : min (L - 2) 1 ≤ 1 := min_le_right _ _
    have hm3 : 0 < min (L - 2) 1 := lt_min (by linarith) one_pos
    obtain ⟨δ, hδ, hnear⟩ := near_gt w L (2 * ((d / 2 + L / 2) / 2)) hL (by linarith)
    exact not_heat_of_unb w d
      (unb_near_of w (d / 2) ((d / 2 + L / 2) / 2) δ (by linarith) hδ hnear)
      (hR1 d (by linarith) (by linarith))
