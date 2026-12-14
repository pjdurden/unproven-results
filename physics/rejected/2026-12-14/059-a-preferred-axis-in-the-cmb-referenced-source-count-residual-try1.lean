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
def ebFactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Source counts predicted from the observed CMB dipole, assuming matter shares the CMB frame. -/
def predictedCounts (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * (w.cmbTemp n / w.T0 - 1))

/-- Observed counts minus CMB-predicted counts. -/
def residual (w : World) (n : S2) : ℝ := w.counts n - predictedCounts w n

/-- The residual sky has a strictly positive maximum direction dominating it everywhere in size. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧ ∀ m : S2, |residual w m| ≤ residual w n

-- @@ Proof
lemma ebFactor_pos (w : World) : 0 < ebFactor w := by
  unfold ebFactor
  have := mul_pos w.hx (add_pos one_pos w.halpha)
  linarith

lemma residual_eq (w : World) (m : S2) :
    residual w m = (w.nbar * ebFactor w / w.c) *
      @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3)) := by
  unfold residual predictedCounts
  rw [w.counts_ellisBaldwin m, w.cmb_kinematic m, mul_div_cancel_left₀ _ w.hT0.ne',
    inner_sub_left]
  unfold ebFactor
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hw' : w.vMat ≠ w.vCMB := hw
  obtain ⟨d, hd_def⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = w.vMat - w.vCMB := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = w.nbar * ebFactor w / w.c := ⟨_, rfl⟩
  have hA : 0 < A := by
    rw [hA_def]
    exact div_pos (mul_pos w.hnbar (ebFactor_pos w)) w.hc
  have hd : d ≠ 0 := by
    rw [hd_def]
    exact sub_ne_zero.mpr hw'
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hu : ‖(‖d‖⁻¹ • d)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  have hin : @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hdn.ne', one_mul]
  have key : ∀ m : S2, residual w m = A * @inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3)) := by
    intro m
    rw [residual_eq, hA_def, hd_def]
  refine ⟨⟨‖d‖⁻¹ • d, mem_sphere_zero_iff_norm.mpr hu⟩, ?_, ?_⟩
  · rw [key]
    show 0 < A * @inner ℝ _ _ d (‖d‖⁻¹ • d)
    rw [hin]
    exact mul_pos hA hdn
  · intro m
    rw [key, key]
    show |A * @inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3))| ≤ A * @inner ℝ _ _ d (‖d‖⁻¹ • d)
    rw [hin, abs_mul, abs_of_pos hA]
    have hm : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    have hb : |@inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3))| ≤ ‖d‖ := by
      calc |@inner ℝ _ _ d (m : EuclideanSpace ℝ (Fin 3))|
          ≤ ‖d‖ * ‖(m : EuclideanSpace ℝ (Fin 3))‖ := abs_real_inner_le_norm _ _
        _ = ‖d‖ := by rw [hm, mul_one]
    exact mul_le_mul_of_nonneg_left hb hA.le

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w ⟨n, hpos, _⟩ heq
  rw [residual_eq, heq, sub_self, inner_zero_left, mul_zero] at hpos
  exact lt_irrefl _ hpos

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, fun h => reverse _ h rfl⟩
