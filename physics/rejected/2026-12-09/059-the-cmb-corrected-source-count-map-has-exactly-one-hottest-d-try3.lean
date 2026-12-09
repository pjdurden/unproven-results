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
/-- Observable cross residual: fractional count anisotropy minus the count anisotropy that the
CMB temperature anisotropy predicts through the Ellis–Baldwin amplification `2 + x(1+α)`. -/
def crossResidual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

/-- The cross residual map has a positive, strict, unique global maximum on the sky:
a single preferred direction determined by the observed maps alone. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < crossResidual w n ∧ ∀ m : S2, m ≠ n → crossResidual w m < crossResidual w n

-- @@ Proof
lemma A_pos (w : World) : 0 < 2 + w.x * (1 + w.alpha) := by
  have := mul_pos w.hx (add_pos one_pos w.halpha)
  linarith

lemma R_eq (w : World) (m : S2) :
    crossResidual w m = (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3)) := by
  have hn : w.nbar ≠ 0 := w.hnbar.ne'
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  unfold crossResidual
  rw [w.counts_ellisBaldwin m, w.cmb_kinematic m, inner_sub_left,
    mul_div_cancel_left₀ _ hn, mul_div_cancel_left₀ _ hT]
  ring

lemma inner_unit (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    @inner ℝ _ _ u v = 1 - ‖u - v‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real u v
  rw [hu, hv, one_pow] at h
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨d, hd_def⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hd : d ≠ 0 := by
    rw [hd_def]; exact sub_ne_zero.mpr h
  have hnd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨n0, hn0_def⟩ : ∃ n0 : EuclideanSpace ℝ (Fin 3), n0 = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  have hn0 : ‖n0‖ = 1 := by
    rw [hn0_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnd]
  have hdn : d = ‖d‖ • n0 := by
    rw [hn0_def, smul_smul, mul_inv_cancel₀ hnd, one_smul]
  let N0 : S2 := ⟨n0, by rw [mem_sphere_zero_iff_norm]; exact hn0⟩
  have hK : 0 < (2 + w.x * (1 + w.alpha)) / w.c := div_pos (A_pos w) w.hc
  have key : ∀ m : S2, crossResidual w m = (2 + w.x * (1 + w.alpha)) / w.c *
      (‖d‖ * (1 - ‖n0 - (m : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / 2)) := by
    intro m
    have hm : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    have hinner : @inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3))
        = ‖d‖ * @inner ℝ _ _ n0 (m : EuclideanSpace ℝ (Fin 3)) := by
      calc @inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3))
          = @inner ℝ _ _ (‖d‖ • n0) (m : EuclideanSpace ℝ (Fin 3)) := by rw [← hdn]
        _ = ‖d‖ * @inner ℝ _ _ n0 (m : EuclideanSpace ℝ (Fin 3)) :=
          real_inner_smul_left _ _ _
    rw [R_eq, ← hd_def, hinner, inner_unit n0 _ hn0 hm]
  have h0 : ‖n0 - ((N0 : S2) : EuclideanSpace ℝ (Fin 3))‖ = 0 := by
    show ‖n0 - n0‖ = 0
    rw [sub_self, norm_zero]
  have e : (1 : ℝ) - (0 : ℝ) ^ 2 / 2 = 1 := by norm_num
  refine ⟨N0, ?_, ?_⟩
  · rw [key N0, h0, e, mul_one]
    exact mul_pos hK hpos
  · intro m hm
    rw [key m, key N0, h0, e]
    have hne : (m : EuclideanSpace ℝ (Fin 3)) ≠ n0 := fun hh => hm (Subtype.ext hh)
    have hp : 0 < ‖n0 - (m : EuclideanSpace ℝ (Fin 3))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hp2 : 0 < ‖n0 - (m : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := pow_pos hp 2
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hpos) hK

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, hn, -⟩ h
  rw [R_eq, h, sub_self, inner_zero_left, mul_zero] at hn
  exact lt_irrefl _ hn

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, fun hr => reverse _ hr rfl⟩
