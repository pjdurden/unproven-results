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
/-- Observed counts minus the counts predicted by converting the CMB temperature
anisotropy into the expected Ellis–Baldwin dipole. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- There is a strictly preferred sky direction: the residual is positive there and
strictly smaller in every other direction. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧ ∀ m : S2, m ≠ n → residual w m < residual w n

-- @@ Proof
lemma residual_eq (w : World) (n : S2) :
    residual w n = w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  have h1 : w.cmbTemp n / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.cmb_kinematic n, mul_div_right_comm, div_self hT, one_mul]
  unfold residual
  rw [h1, w.counts_ellisBaldwin n, inner_sub_left]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hu : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hu' : ‖w.vMat - w.vCMB‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hD : 0 < 2 + w.x * (1 + w.alpha) := by
    have h1 : 0 < w.x * (1 + w.alpha) := mul_pos w.hx (by linarith [w.halpha])
    linarith
  have hK : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c :=
    div_pos (mul_pos w.hnbar hD) w.hc
  have hmem : ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)
      ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu']
  obtain ⟨n0, hn0⟩ : ∃ n0 : S2, (n0 : EuclideanSpace ℝ (Fin 3))
      = ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) := ⟨⟨_, hmem⟩, rfl⟩
  have hval : @inner ℝ _ _ (w.vMat - w.vCMB)
      (‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)) = ‖w.vMat - w.vCMB‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hu', one_mul]
  have hm1 : ∀ m : S2, ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    fun m => mem_sphere_zero_iff_norm.mp m.2
  refine ⟨n0, ?_, ?_⟩
  · rw [residual_eq, hn0, hval]
    exact mul_pos hK (norm_pos_iff.mpr hu)
  · intro m hm
    rw [residual_eq, residual_eq, hn0, hval]
    have hle : @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))
        ≤ ‖w.vMat - w.vCMB‖ := by
      have := real_inner_le_norm (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))
      rwa [hm1 m, mul_one] at this
    have hne : @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))
        ≠ ‖w.vMat - w.vCMB‖ := by
      intro heq
      apply hm
      have h2 : @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3))
          = ‖w.vMat - w.vCMB‖ * ‖(m : EuclideanSpace ℝ (Fin 3))‖ := by
        rw [hm1 m, mul_one]; exact heq
      have h3 := inner_eq_norm_mul_iff_real.mp h2
      rw [hm1 m, one_smul] at h3
      apply Subtype.ext
      rw [hn0]
      calc (m : EuclideanSpace ℝ (Fin 3))
          = ‖w.vMat - w.vCMB‖⁻¹ • (‖w.vMat - w.vCMB‖ • (m : EuclideanSpace ℝ (Fin 3))) := by
            rw [smul_smul, inv_mul_cancel₀ hu', one_smul]
        _ = ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) := by rw [← h3]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne) hK

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, hn, -⟩
  rw [residual_eq] at hn
  have h0 : @inner ℝ _ _ ((mkWorld 0 0 hC hC).vMat - (mkWorld 0 0 hC hC).vCMB)
      (n : EuclideanSpace ℝ (Fin 3)) = 0 := by
    show @inner ℝ _ _ ((0 : EuclideanSpace ℝ (Fin 3)) - 0) (n : EuclideanSpace ℝ (Fin 3)) = 0
    simp
  rw [h0, mul_zero] at hn
  exact lt_irrefl 0 hn

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR heq
  obtain ⟨n, hn, -⟩ := hR
  rw [residual_eq, heq, sub_self, inner_zero_left, mul_zero] at hn
  exact lt_irrefl 0 hn
