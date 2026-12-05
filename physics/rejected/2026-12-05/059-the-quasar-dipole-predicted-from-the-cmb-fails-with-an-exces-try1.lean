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
/-- Observed counts minus the counts predicted from the CMB temperature map
via the Ellis–Baldwin factor. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- There is an antipodal pair of directions with an excess of sources over the
CMB-based prediction along one and a deficit along the other. -/
def Result (w : World) : Prop :=
  ∃ n m : S2, (m : EuclideanSpace ℝ (Fin 3)) = -(n : EuclideanSpace ℝ (Fin 3)) ∧
    0 < residual w n ∧ residual w m < 0

-- @@ Proof
theorem residual_eq (w : World) (n : S2) :
    residual w n = w.nbar * (2 + w.x * (1 + w.alpha)) *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  unfold residual
  rw [w.cmb_kinematic n, w.counts_ellisBaldwin n, inner_sub_left]
  have h1 : w.T0 * (1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c) / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [mul_comm, mul_div_assoc, div_self hT, mul_one]
  rw [h1]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨u, hu_def⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), u = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hu : u ≠ 0 := by rw [hu_def]; exact sub_ne_zero.mpr hw
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hne : ‖u‖ ≠ 0 := hnu.ne'
  have hn0 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have hm0 : ‖-(‖u‖⁻¹ • u)‖ = 1 := by rw [norm_neg, hn0]
  have hK : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
    linarith
  have hin : @inner ℝ _ _ u (‖u‖⁻¹ • u) = ‖u‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  obtain ⟨n, hn⟩ : ∃ n : S2, (n : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u :=
    ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn0⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : S2, (m : EuclideanSpace ℝ (Fin 3)) = -(‖u‖⁻¹ • u) :=
    ⟨⟨_, mem_sphere_zero_iff_norm.mpr hm0⟩, rfl⟩
  refine ⟨n, m, by rw [hm, hn], ?_, ?_⟩
  · rw [residual_eq, ← hu_def, hn, hin]
    exact div_pos (mul_pos (mul_pos w.hnbar hK) hnu) w.hc
  · rw [residual_eq, ← hu_def, hm, inner_neg_right, hin]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos w.hnbar hK) (neg_neg_of_pos hnu)) w.hc

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, m, _, h1, _⟩
  rw [residual_eq] at h1
  simp [mkWorld] at h1

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, m, _, h1, _⟩ heq
  rw [residual_eq, heq, sub_self, inner_zero_left] at h1
  simp at h1
