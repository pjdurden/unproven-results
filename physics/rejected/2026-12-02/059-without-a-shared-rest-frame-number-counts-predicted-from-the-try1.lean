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
/-- Observed counts minus the counts predicted from the CMB temperature map if matter
shared the CMB rest frame. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

def Result (w : World) : Prop :=
  ∃ n m : S2, (m : EuclideanSpace ℝ (Fin 3)) = -(n : EuclideanSpace ℝ (Fin 3)) ∧
    0 < residual w n ∧ residual w m < 0

-- @@ Proof
theorem residual_eq (w : World) (n : S2) :
    residual w n = w.nbar * (2 + w.x * (1 + w.alpha)) *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  unfold residual
  rw [w.counts_ellisBaldwin n, w.cmb_kinematic n, mul_div_cancel_left₀ _ hT, inner_sub_left]
  ring

theorem residual_zero_of_eq (w : World) (h : w.vMat = w.vCMB) (n : S2) :
    residual w n = 0 := by
  rw [residual_eq, h, sub_self, inner_zero_left]
  simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨d, hd_eq⟩ : ∃ d, d = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hd : d ≠ 0 := by rw [hd_eq]; exact sub_ne_zero.mpr h
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨u, hu_eq⟩ : ∃ u, u = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [hu_eq, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm.ne'
  have hnu : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
  have hi : 0 < @inner ℝ _ _ d u := by
    rw [hu_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hnorm) (pow_pos hnorm 2)
  have hi' : @inner ℝ _ _ d (-u) < 0 := by
    rw [inner_neg_right]; linarith
  have hK : 0 < 2 + w.x * (1 + w.alpha) := by
    have h1 : 0 < 1 + w.alpha := by linarith [w.halpha]
    have := mul_pos w.hx h1
    linarith
  refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, ⟨-u, mem_sphere_zero_iff_norm.mpr hnu⟩,
    rfl, ?_, ?_⟩
  · rw [residual_eq, ← hd_eq]
    exact div_pos (mul_pos (mul_pos w.hnbar hK) hi) w.hc
  · rw [residual_eq, ← hd_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos w.hnbar hK) hi') w.hc

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, m, _, hn, _⟩
  rw [residual_zero_of_eq (mkWorld 0 0 hC hC) rfl n] at hn
  exact lt_irrefl _ hn

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, m, _, hn, _⟩ heq
  rw [residual_zero_of_eq w heq n] at hn
  exact lt_irrefl _ hn
