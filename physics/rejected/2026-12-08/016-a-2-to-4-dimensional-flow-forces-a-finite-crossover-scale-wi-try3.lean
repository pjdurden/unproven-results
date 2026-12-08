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
/-- For every intermediate dimension `c ∈ (2,4)` there is a finite diffusion scale `s`
at which the spectral dimension equals `c` exactly, and at which `σ^(c/2) P(σ)` attains
its global maximum over all scales, giving the uniform bound
`P σ ≤ (s^(c/2) P s) σ^(-c/2)` for all `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 →
    ∃ s : ℝ, 0 < s ∧
      (∀ σ : ℝ, 0 < σ → σ ^ (c / 2) * w.P σ ≤ s ^ (c / 2) * w.P s) ∧
      specDim w s = c

-- @@ Proof
lemma g_deriv (w : World) (a σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => x ^ a * w.P x)
      (σ ^ (a - 1) * w.P σ * (a - specDim w σ / 2)) σ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * σ ^ (a - 1)) σ :=
    Real.hasDerivAt_rpow_const (Or.inl hσ.ne')
  have h2 := h1.mul (w.P_deriv σ hσ)
  convert h2 using 1
  have hP : w.P σ ≠ 0 := (w.P_pos σ hσ).ne'
  have hr : σ ^ a = σ ^ (a - 1) * σ := by
    rw [Real.rpow_sub_one hσ.ne', div_mul_cancel₀ _ hσ.ne']
  have hD : w.P σ * specDim w σ = -2 * σ * w.P' σ := by
    simp only [specDim, specDimOf]
    field_simp
  linear_combination (-(σ ^ (a - 1)) / 2) * hD - w.P' σ * hr

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h c hc2 hc4
  have hd : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun x : ℝ => x ^ (c / 2) * w.P x)
      (σ ^ (c / 2 - 1) * w.P σ * (c / 2 - specDim w σ / 2)) σ :=
    fun σ hσ => g_deriv w (c / 2) σ hσ
  have hcoef : ∀ σ : ℝ, 0 < σ → 0 < σ ^ (c / 2 - 1) * w.P σ := fun σ hσ =>
    mul_pos (Real.rpow_pos_of_pos hσ _) (w.P_pos σ hσ)
  have hUV : {x : ℝ | specDim w x < c} ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
    h.eventually (gt_mem_nhds hc2)
  obtain ⟨U, hUo, hU0, hUsub⟩ := mem_nhdsWithin.mp hUV
  obtain ⟨u, hu0, hball⟩ := Metric.isOpen_iff.mp hUo 0 hU0
  have hsub : ∀ x : ℝ, 0 < x → x < u → specDim w x < c := by
    intro x hx1 hx2
    have hxb : x ∈ Metric.ball (0:ℝ) u := by
      first
        | (rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx1]; exact hx2)
        | (rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    exact hUsub ⟨hball hxb, hx1⟩
  obtain ⟨δ, hδ0, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < u := ⟨u / 2, by linarith, by linarith⟩
  have hIR : ∀ᶠ σ in Filter.atTop, c < specDim w σ :=
    w.ir_four.eventually (lt_mem_nhds hc4)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hIR
  obtain ⟨N, hNM, hNu⟩ : ∃ N : ℝ, M ≤ N ∧ u + 1 ≤ N :=
    ⟨max M (u + 1), le_max_left _ _, le_max_right _ _⟩
  have hN0 : 0 < N := by linarith
  have hδN : δ ≤ N := by linarith
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt (fun x : ℝ => x ^ (c / 2) * w.P x) x :=
    fun x hx => (hd x hx).continuousAt
  have hmono : MonotoneOn (fun x : ℝ => x ^ (c / 2) * w.P x) (Set.Ioc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ) ?_ ?_ ?_
    · intro x hx
      exact (hcont x hx.1).continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hd x hx.1).deriv]
      have hlt : specDim w x < c := hsub x hx.1 (lt_trans hx.2 hδu)
      exact (mul_pos (hcoef x hx.1) (by linarith)).le
  have hanti : AntitoneOn (fun x : ℝ => x ^ (c / 2) * w.P x) (Set.Ici N) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici N) ?_ ?_ ?_
    · intro x hx
      exact (hcont x (lt_of_lt_of_le hN0 hx)).continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      exact (hd x (lt_trans hN0 hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hd x (lt_trans hN0 hx)).deriv]
      have hgt : c < specDim w x := hM x (le_trans hNM (le_of_lt hx))
      exact (mul_neg_of_pos_of_neg (hcoef x (lt_trans hN0 hx)) (by linarith)).le
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hδN)
    (fun x hx => (hcont x (lt_of_lt_of_le hδ0 hx.1)).continuousWithinAt)
  have hs0 : 0 < s := lt_of_lt_of_le hδ0 hs.1
  have hNmem : N ∈ Set.Ici N := Set.mem_Ici.2 (le_refl N)
  have hglob : ∀ σ : ℝ, 0 < σ → σ ^ (c / 2) * w.P σ ≤ s ^ (c / 2) * w.P s := by
    intro σ hσ
    rcases le_total σ δ with h1 | h1
    · exact le_trans (hmono ⟨hσ, h1⟩ ⟨hδ0, le_refl δ⟩ h1)
        (isMaxOn_iff.mp hsmax δ ⟨le_refl δ, hδN⟩)
    · rcases le_total σ N with h2 | h2
      · exact isMaxOn_iff.mp hsmax σ ⟨h1, h2⟩
      · exact le_trans (hanti hNmem (Set.mem_Ici.2 h2) h2)
          (isMaxOn_iff.mp hsmax N ⟨hδN, le_refl N⟩)
  have hloc : IsLocalMax (fun x : ℝ => x ^ (c / 2) * w.P x) s :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs0) (fun y hy => hglob y hy)
  have h0 := hloc.hasDerivAt_eq_zero (hd s hs0)
  refine ⟨s, hs0, hglob, ?_⟩
  rcases mul_eq_zero.mp h0 with h3 | h3
  · exact absurd h3 (hcoef s hs0).ne'
  · linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  obtain ⟨s, hs, -, hd⟩ := h 3 (by norm_num) (by norm_num)
  have h4 : specDim w2 s = 4 := P2_eq s hs
  rw [h4] at hd
  norm_num at hd
