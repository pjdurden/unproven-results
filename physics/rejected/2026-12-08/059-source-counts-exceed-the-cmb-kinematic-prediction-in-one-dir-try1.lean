-- @@ Hyp
/-- Celestial sphere of observation directions (unit vectors). -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A world with an observer, the CMB and a population of distant radio sources or quasars,
to first order in v/c.
* `vCMB` is the observer's velocity relative to the CMB rest frame, read off from the
  kinematic CMB temperature dipole.
* `vMat` is the observer's velocity relative to the rest frame of the large-scale matter
  distribution, i.e. the frame in which the source counts are isotropic. It is read off from
  the Ellis–Baldwin dipole in the number counts: amplitude `(2 + x(1+α)) v/c`, where `x` is
  the integral count slope and `α` the spectral index.
These are modelling assumptions only. Nothing here says whether the two frames coincide. -/
structure World : Type where
  c : ℝ
  hc : 0 < c
  T0 : ℝ
  hT0 : 0 < T0
  vCMB : EuclideanSpace ℝ (Fin 3)
  vMat : EuclideanSpace ℝ (Fin 3)
  hvCMB : ‖vCMB‖ < c
  hvMat : ‖vMat‖ < c
  x : ℝ
  hx : 0 < x
  alpha : ℝ
  halpha : 0 < alpha
  nbar : ℝ
  hnbar : 0 < nbar
  cmbTemp : S2 → ℝ
  counts : S2 → ℝ
  cmb_kinematic :
    ∀ n : S2, cmbTemp n = T0 * (1 + @inner ℝ _ _ vCMB (n : EuclideanSpace ℝ (Fin 3)) / c)
  counts_ellisBaldwin :
    ∀ n : S2, counts n =
      nbar * (1 + (2 + x * (1 + alpha)) * @inner ℝ _ _ vMat (n : EuclideanSpace ℝ (Fin 3)) / c)

/-- The cosmological principle fails in the Secrest–Sarkar sense: matter and the CMB do not
share a rest frame. Seen from the CMB frame, the matter distribution then has a real dipole,
which is a preferred direction on the largest scales. -/
def Hypothesis (w : World) : Prop := w.vMat ≠ w.vCMB

/-- Build a world from the two velocities, with c = 1, T0 = nbar = 1 and x = α = 1. -/
def mkWorld (vC vM : EuclideanSpace ℝ (Fin 3)) (hC : ‖vC‖ < 1) (hM : ‖vM‖ < 1) : World where
  c := 1
  hc := one_pos
  T0 := 1
  hT0 := one_pos
  vCMB := vC
  vMat := vM
  hvCMB := hC
  hvMat := hM
  x := 1
  hx := one_pos
  alpha := 1
  halpha := one_pos
  nbar := 1
  hnbar := one_pos
  cmbTemp := fun n => 1 * (1 + @inner ℝ _ _ vC (n : EuclideanSpace ℝ (Fin 3)) / 1)
  counts := fun n =>
    1 * (1 + (2 + 1 * (1 + 1)) * @inner ℝ _ _ vM (n : EuclideanSpace ℝ (Fin 3)) / 1)
  cmb_kinematic := fun _ => rfl
  counts_ellisBaldwin := fun _ => rfl

theorem sat : ∃ w, Hypothesis w := by
  have he : ‖(EuclideanSpace.basisFun (Fin 3) ℝ) 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hv : ‖((1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ) 0)‖ = 1 / 2 := by
    rw [norm_smul, he, Real.norm_eq_abs]; norm_num
  have hM : ‖((1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ) 0)‖ < 1 := by
    rw [hv]; norm_num
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 ((1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ) 0) hC hM, ?_⟩
  intro h
  have h2 : ‖((1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ) 0)‖
      = ‖(0 : EuclideanSpace ℝ (Fin 3))‖ := congrArg norm h
  rw [hv, norm_zero] at h2
  norm_num at h2

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, fun h => h rfl⟩

-- @@ Stmt
/-- Source counts predicted from the CMB temperature map, assuming the count dipole is
purely kinematic with the CMB velocity (Ellis–Baldwin amplitude). -/
def kinPred (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Somewhere the counts exceed the CMB-kinematic prediction, and somewhere they fall short. -/
def Result (w : World) : Prop :=
  ∃ n m : S2, kinPred w n < w.counts n ∧ w.counts m < kinPred w m

-- @@ Proof
lemma resid (w : World) (n : S2) :
    w.counts n - kinPred w n =
      w.nbar * (2 + w.x * (1 + w.alpha)) *
        @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT : w.T0 ≠ 0 := ne_of_gt w.hT0
  have hc : w.c ≠ 0 := ne_of_gt w.hc
  have h1 : w.cmbTemp n / w.T0 - 1
      = @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.cmb_kinematic n]
    first
      | (rw [mul_div_cancel_left₀ _ hT, add_sub_cancel_left])
      | (field_simp; ring)
      | field_simp
  unfold kinPred
  rw [h1, w.counts_ellisBaldwin n, inner_sub_left]
  ring

lemma prefactor_pos (w : World) : 0 < 2 + w.x * (1 + w.alpha) := by
  have h := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hu : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hnu : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hu
  have hn : ‖‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)‖ = 1 := by
    first
      | (rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hnu)])
      | (rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnu)])
  have hm : ‖-(‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB))‖ = 1 := by
    rw [norm_neg, hn]
  have hin : 0 < @inner ℝ _ _ (w.vMat - w.vCMB)
      (‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hnu) (pow_pos hnu 2)
  have hin' : @inner ℝ _ _ (w.vMat - w.vCMB)
      (-(‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB))) < 0 := by
    rw [inner_neg_right]
    linarith
  have hA := prefactor_pos w
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hm⟩, ?_, ?_⟩
  · rw [← sub_pos, resid]
    exact div_pos (mul_pos (mul_pos w.hnbar hA) hin) w.hc
  · rw [← sub_neg, resid]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos w.hnbar hA) hin') w.hc

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR heq
  obtain ⟨n, _m, h1, _h2⟩ := hR
  have hr := resid w n
  rw [heq, sub_self, inner_zero_left, mul_zero, zero_div] at hr
  linarith

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
