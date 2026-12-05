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
/-- Integrand of the short-distance part of the spectral zeta function,
`Γ(s) ζ(s) ⊇ ∫₀¹ σ^(s-1) P(σ) dσ`. -/
def zetaIntegrand (w : World) (s : ℝ) : ℝ → ℝ := fun σ => σ ^ (s - 1) * w.P σ

/-- The UV abscissa of convergence of the spectral zeta function is exactly `1`
(Weyl-law dimension `2`): convergent for every `s > 1`, divergent for every `s < 1`. -/
def Result (w : World) : Prop :=
  (∀ s : ℝ, 1 < s → MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1)) ∧
  (∀ s : ℝ, s < 1 → ¬ MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1))

-- @@ Proof
lemma tilt_hasDeriv (w : World) (D x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (w.P y) + D / 2 * Real.log y)
      (w.P' x / w.P x + D / 2 * x⁻¹) x :=
  ((w.P_deriv x hx).log (w.P_pos x hx).ne').add
    ((Real.hasDerivAt_log hx.ne').const_mul (D / 2))

lemma slope_nonneg (w : World) (D x : ℝ) (hx : 0 < x) (h : specDim w x ≤ D) :
    0 ≤ w.P' x / w.P x + D / 2 * x⁻¹ := by
  have hq : specDim w x = -2 * (x * (w.P' x / w.P x)) := by
    unfold specDim specDimOf; ring
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have e : (w.P' x / w.P x + D / 2 * x⁻¹) * (2 * x)
      = 2 * (x * (w.P' x / w.P x)) + D * (x * x⁻¹) := by ring
  rw [hx1] at e
  by_contra hneg
  have hneg' : w.P' x / w.P x + D / 2 * x⁻¹ < 0 := not_le.mp hneg
  have := mul_neg_of_neg_of_pos hneg' (by linarith : (0:ℝ) < 2 * x)
  rw [e] at this
  linarith

lemma slope_nonpos (w : World) (D x : ℝ) (hx : 0 < x) (h : D ≤ specDim w x) :
    w.P' x / w.P x + D / 2 * x⁻¹ ≤ 0 := by
  have hq : specDim w x = -2 * (x * (w.P' x / w.P x)) := by
    unfold specDim specDimOf; ring
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have e : (w.P' x / w.P x + D / 2 * x⁻¹) * (2 * x)
      = 2 * (x * (w.P' x / w.P x)) + D * (x * x⁻¹) := by ring
  rw [hx1] at e
  by_contra hpos
  have hpos' : 0 < w.P' x / w.P x + D / 2 * x⁻¹ := not_le.mp hpos
  have := mul_pos hpos' (by linarith : (0:ℝ) < 2 * x)
  rw [e] at this
  linarith

lemma rpow_form (q a x D : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 < x) :
    q * a ^ (D / 2) * x ^ (-(D / 2)) =
      Real.exp (Real.log q + D / 2 * Real.log a - D / 2 * Real.log x) := by
  have e1 : x ^ (-(D / 2)) = (Real.exp (D / 2 * Real.log x))⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  have e2 : a ^ (D / 2) = Real.exp (D / 2 * Real.log a) := by
    rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a)]
  rw [e1, e2, Real.exp_sub, Real.exp_add, Real.exp_log hq]
  ring

lemma upper_bound (w : World) (D a : ℝ) (ha : 0 < a)
    (hD : ∀ x, 0 < x → x ≤ a → specDim w x ≤ D) (x : ℝ) (hx : 0 < x) (hxa : x ≤ a) :
    w.P x ≤ w.P a * a ^ (D / 2) * x ^ (-(D / 2)) := by
  have hmono : MonotoneOn (fun y => Real.log (w.P y) + D / 2 * Real.log y) (Set.Ioc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 a)
    · intro y hy
      exact (tilt_hasDeriv w D y hy.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro y hy
      exact (tilt_hasDeriv w D y hy.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro y hy
      rw [(tilt_hasDeriv w D y hy.1).deriv]
      exact slope_nonneg w D y hy.1 (hD y hy.1 hy.2.le)
  have hle : Real.log (w.P x) + D / 2 * Real.log x ≤ Real.log (w.P a) + D / 2 * Real.log a :=
    hmono ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
  rw [rpow_form (w.P a) a x D (w.P_pos a ha) ha hx]
  calc w.P x = Real.exp (Real.log (w.P x)) := (Real.exp_log (w.P_pos x hx)).symm
    _ ≤ Real.exp (Real.log (w.P a) + D / 2 * Real.log a - D / 2 * Real.log x) :=
      Real.exp_le_exp.mpr (by linarith)

lemma lower_bound (w : World) (D a : ℝ) (ha : 0 < a)
    (hD : ∀ x, 0 < x → x ≤ a → D ≤ specDim w x) (x : ℝ) (hx : 0 < x) (hxa : x ≤ a) :
    w.P a * a ^ (D / 2) * x ^ (-(D / 2)) ≤ w.P x := by
  have hanti : AntitoneOn (fun y => Real.log (w.P y) + D / 2 * Real.log y) (Set.Ioc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
    · intro y hy
      exact (tilt_hasDeriv w D y hy.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro y hy
      exact (tilt_hasDeriv w D y hy.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro y hy
      rw [(tilt_hasDeriv w D y hy.1).deriv]
      exact slope_nonpos w D y hy.1 (hD y hy.1 hy.2.le)
  have hle : Real.log (w.P a) + D / 2 * Real.log a ≤ Real.log (w.P x) + D / 2 * Real.log x :=
    hanti ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
  rw [rpow_form (w.P a) a x D (w.P_pos a ha) ha hx]
  calc Real.exp (Real.log (w.P a) + D / 2 * Real.log a - D / 2 * Real.log x)
        ≤ Real.exp (Real.log (w.P x)) := Real.exp_le_exp.mpr (by linarith)
    _ = w.P x := Real.exp_log (w.P_pos x hx)

lemma eventually_le (w : World) (hw : Hypothesis w) (D : ℝ) (hD : 2 < D) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ x, 0 < x → x ≤ a → specDim w x ≤ D := by
  have ht : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hw
  have h1 : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w x < D :=
    ht.eventually (gt_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨u, hu, hsub⟩ := h1
  refine ⟨min (u / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  intro x hx hxa
  have hxu : x < u := lt_of_le_of_lt (hxa.trans (min_le_left _ _)) (by linarith)
  have hd : dist x 0 < u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    exact hxu
  exact (hsub hd hx).le

lemma eventually_ge (w : World) (hw : Hypothesis w) (D : ℝ) (hD : D < 2) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ x, 0 < x → x ≤ a → D ≤ specDim w x := by
  have ht : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := hw
  have h1 : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), D < specDim w x :=
    ht.eventually (lt_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨u, hu, hsub⟩ := h1
  refine ⟨min (u / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  intro x hx hxa
  have hxu : x < u := lt_of_le_of_lt (hxa.trans (min_le_left _ _)) (by linarith)
  have hd : dist x 0 < u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    exact hxu
  exact (hsub hd hx).le

lemma cont_integrand (w : World) (s : ℝ) : ContinuousOn (zetaIntegrand w s) (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  exact ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hx0.ne')).continuousAt.mul
    (w.P_deriv x hx0).continuousAt).continuousWithinAt

lemma integ_of_le (w : World) (s D a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hD : ∀ x, 0 < x → x ≤ a → specDim w x ≤ D) (hs : D / 2 < s) :
    MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1) := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le ha1]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hg : MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ (s - 1 + -(D / 2))) (Set.Ioc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hcont : ContinuousOn (zetaIntegrand w s) (Set.Ioc 0 a) :=
      (cont_integrand w s).mono (fun x (hx : x ∈ Set.Ioc (0:ℝ) a) => hx.1)
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.Integrable.const_mul hg (w.P a * a ^ (D / 2))) ?_ ?_
    · exact hcont.aestronglyMeasurable measurableSet_Ioc
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall ?_)
      intro x hx
      have hx0 : 0 < x := hx.1
      have hb := upper_bound w D a ha hD x hx0 hx.2
      have hr : 0 ≤ x ^ (s - 1) := Real.rpow_nonneg hx0.le _
      show ‖x ^ (s - 1) * w.P x‖ ≤ w.P a * a ^ (D / 2) * x ^ (s - 1 + -(D / 2))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (w.P_pos x hx0).le)]
      calc x ^ (s - 1) * w.P x
          ≤ x ^ (s - 1) * (w.P a * a ^ (D / 2) * x ^ (-(D / 2))) :=
            mul_le_mul_of_nonneg_left hb hr
        _ = w.P a * a ^ (D / 2) * x ^ (s - 1 + -(D / 2)) := by
            rw [Real.rpow_add hx0]; ring
  · have hc : ContinuousOn (zetaIntegrand w s) (Set.Icc a 1) :=
      (cont_integrand w s).mono
        (fun x (hx : x ∈ Set.Icc a (1:ℝ)) => (lt_of_lt_of_le ha hx.1 : (0:ℝ) < x))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma not_integ_of_ge (w : World) (s a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hD : ∀ x, 0 < x → x ≤ a → 2 * s ≤ specDim w x) :
    ¬ MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1) := by
  intro hint
  have hint' := hint.mono_set (Set.Ioc_subset_Ioc_right ha1)
  set C := w.P a * a ^ (2 * s / 2) with hC
  have hCpos : 0 < C := mul_pos (w.P_pos a ha) (Real.rpow_pos_of_pos ha _)
  have hcinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 a) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx.1
    exact (continuousAt_inv₀ hx0.ne').continuousWithinAt
  have hinv : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 a) := by
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.Integrable.const_mul hint' C⁻¹) ?_ ?_
    · exact hcinv.aestronglyMeasurable measurableSet_Ioc
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall ?_)
      intro x hx
      have hx0 : 0 < x := hx.1
      have hb := lower_bound w (2 * s) a ha hD x hx0 hx.2
      show ‖x⁻¹‖ ≤ C⁻¹ * (x ^ (s - 1) * w.P x)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
      have hr : 0 ≤ x ^ (s - 1) := Real.rpow_nonneg hx0.le _
      have h1 : C * x⁻¹ ≤ x ^ (s - 1) * w.P x := by
        calc C * x⁻¹ = x ^ (s - 1) * (C * x ^ (-(2 * s / 2))) := by
              rw [mul_left_comm, ← Real.rpow_add hx0,
                show s - 1 + -(2 * s / 2) = -1 by ring, Real.rpow_neg_one]
          _ ≤ x ^ (s - 1) * w.P x := mul_le_mul_of_nonneg_left hb hr
      calc x⁻¹ = C⁻¹ * (C * x⁻¹) := by
            rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
        _ ≤ C⁻¹ * (x ^ (s - 1) * w.P x) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCpos.le)
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hinv
  rcases intervalIntegrable_inv_iff.mp hii with h | h
  · exact ha.ne h
  · exact h Set.left_mem_uIcc

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨a, ha, ha1, hD⟩ := eventually_le w hw (1 + s) (by linarith)
    exact integ_of_le w s (1 + s) a ha ha1 hD (by linarith)
  · obtain ⟨a, ha, ha1, hD⟩ := eventually_ge w hw (2 * s) (by linarith)
    exact not_integ_of_ge w s a ha ha1 hD

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun h => ?_⟩
  exact not_integ_of_ge w2 2 1 one_pos le_rfl
    (fun x hx _ => by
      rw [show specDim w2 x = 4 from P2_eq x hx]
      norm_num)
    (h.1 2 (by norm_num))
