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
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Residual of the kinematic test: observed count fluctuation minus the count fluctuation
predicted from the CMB temperature fluctuation if matter shared the CMB frame. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - ebAmp w * (w.cmbTemp n / w.T0 - 1)

/-- Some sky direction has a strictly positive residual, of size `D ‖vMat - vCMB‖ / c`,
and no direction has a residual of larger magnitude. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧
    residual w n = ebAmp w * ‖w.vMat - w.vCMB‖ / w.c ∧
    ∀ m : S2, |residual w m| ≤ residual w n

-- @@ Proof
lemma ebAmp_pos (w : World) : 0 < ebAmp w := by
  unfold ebAmp
  have h1 : (0 : ℝ) < 1 + w.alpha := by linarith [w.halpha]
  have := mul_pos w.hx h1
  linarith

lemma residual_eq (w : World) (n : S2) :
    residual w n = ebAmp w *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have h1 : w.counts n / w.nbar
      = 1 + ebAmp w * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.counts_ellisBaldwin n]
    unfold ebAmp
    first
      | exact mul_div_cancel_left₀ _ w.hnbar.ne'
      | simp [w.hnbar.ne']
      | field_simp
  have h2 : w.cmbTemp n / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.cmb_kinematic n]
    first
      | exact mul_div_cancel_left₀ _ w.hT0.ne'
      | simp [w.hT0.ne']
      | field_simp
  unfold residual
  rw [h1, h2, inner_sub_left]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hu : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hne : ‖w.vMat - w.vCMB‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hpos : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hu
  have hD := ebAmp_pos w
  have hmem : ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)
      ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  obtain ⟨n0, hn0⟩ : ∃ n0 : S2,
      (n0 : EuclideanSpace ℝ (Fin 3)) = ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) :=
    ⟨⟨_, hmem⟩, rfl⟩
  have key : @inner ℝ _ _ (w.vMat - w.vCMB) (n0 : EuclideanSpace ℝ (Fin 3))
      = ‖w.vMat - w.vCMB‖ := by
    rw [hn0, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  have hr0 : residual w n0 = ebAmp w * ‖w.vMat - w.vCMB‖ / w.c := by
    rw [residual_eq, key]
  refine ⟨n0, ?_, hr0, ?_⟩
  · rw [hr0]
    exact div_pos (mul_pos hD hpos) w.hc
  · intro m
    have hm : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    have hi : |@inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))|
        ≤ ‖w.vMat - w.vCMB‖ := by
      have := abs_real_inner_le_norm (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))
      rwa [hm, mul_one] at this
    rw [hr0, residual_eq, abs_div, abs_mul, abs_of_pos hD, abs_of_pos w.hc,
      div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hD.le)
      (inv_nonneg.mpr w.hc.le)

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, hpos, -, -⟩
  have h0 : (mkWorld 0 0 hC hC).vMat - (mkWorld 0 0 hC hC).vCMB = 0 := by
    show (0 : EuclideanSpace ℝ (Fin 3)) - 0 = 0
    exact sub_self _
  rw [residual_eq, h0] at hpos
  simp at hpos

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, hpos, -, -⟩ h
  rw [residual_eq, h, sub_self] at hpos
  simp at hpos
