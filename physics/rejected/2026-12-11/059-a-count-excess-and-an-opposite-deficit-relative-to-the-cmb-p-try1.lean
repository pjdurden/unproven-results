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
/-- Source counts predicted from the CMB dipole under the purely kinematic interpretation. -/
def predicted (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- The opposite direction on the celestial sphere. -/
def antipode (n : S2) : S2 :=
  ⟨-(n : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp n.2⟩

/-- There is an axis with a strict count excess over the CMB-based prediction at one end
and a strict deficit at the other. -/
def Result (w : World) : Prop :=
  ∃ n : S2, w.counts n > predicted w n ∧ w.counts (antipode n) < predicted w (antipode n)

-- @@ Proof
lemma key (w : World) (n : S2) :
    w.counts n - predicted w n =
      w.nbar * (2 + w.x * (1 + w.alpha)) *
        @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT := w.hT0.ne'
  unfold predicted
  rw [w.counts_ellisBaldwin n, w.cmb_kinematic n, inner_sub_left,
    mul_div_cancel_left₀ _ hT]
  ring

lemma noResult (w : World) (h : w.vMat = w.vCMB) : ¬ Result w := by
  rintro ⟨n, h1, -⟩
  have k := key w n
  rw [h, sub_self, inner_zero_left, mul_zero, zero_div] at k
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨d, hd⟩ : ∃ d, d = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.mpr h
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hu : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  let n : S2 := ⟨‖d‖⁻¹ • d, mem_sphere_zero_iff_norm.mpr hu⟩
  have hin : @inner ℝ _ _ d (n : EuclideanSpace ℝ (Fin 3)) = ‖d‖ := by
    show @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn.ne', one_mul]
  have hK : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (add_pos one_pos w.halpha)
    linarith
  have hpos : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) * ‖d‖ / w.c :=
    div_pos (mul_pos (mul_pos w.hnbar hK) hn) w.hc
  refine ⟨n, ?_, ?_⟩
  · have k1 := key w n
    rw [← hd, hin] at k1
    linarith
  · have k2 := key w (antipode n)
    rw [← hd, show ((antipode n : S2) : EuclideanSpace ℝ (Fin 3))
        = -(n : EuclideanSpace ℝ (Fin 3)) from rfl, inner_neg_right, hin] at k2
    have e : w.nbar * (2 + w.x * (1 + w.alpha)) * (-‖d‖) / w.c
        = -(w.nbar * (2 + w.x * (1 + w.alpha)) * ‖d‖ / w.c) := by ring
    linarith

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  refine ⟨w, noResult w ?_⟩
  unfold Hypothesis at hw
  exact not_not.mp hw

theorem reverse : ∀ w : World, Result w → Hypothesis w :=
  fun w hr h => noResult w h hr
