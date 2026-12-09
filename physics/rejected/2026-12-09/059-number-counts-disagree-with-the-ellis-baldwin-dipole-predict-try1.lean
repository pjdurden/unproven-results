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
/-- Count anisotropy left over after subtracting the Ellis–Baldwin dipole predicted
from the CMB dipole. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

def Result (w : World) : Prop :=
  ∃ n m : S2, 0 < residual w n ∧ residual w m < 0

-- @@ Proof
lemma K_pos (w : World) : 0 < 2 + w.x * (1 + w.alpha) := by
  have h1 : (0 : ℝ) < 1 + w.alpha := by linarith [w.halpha]
  have := mul_pos w.hx h1
  linarith

lemma residual_eq (w : World) (n : S2) :
    residual w n = (2 + w.x * (1 + w.alpha)) *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold residual
  rw [w.counts_ellisBaldwin n, w.cmb_kinematic n, inner_sub_left]
  have h1 := w.hnbar.ne'
  have h2 := w.hT0.ne'
  have h3 := w.hc.ne'
  field_simp
  ring

lemma inner_unit_pos (d : EuclideanSpace ℝ (Fin 3)) (hn : ‖d‖ ≠ 0) :
    @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]

lemma inner_unit_neg (d : EuclideanSpace ℝ (Fin 3)) (hn : ‖d‖ ≠ 0) :
    @inner ℝ _ _ d ((-‖d‖⁻¹) • d) = -‖d‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, neg_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  set d := w.vMat - w.vCMB with hd_def
  have hd : d ≠ 0 := sub_ne_zero.mpr hw
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hK := K_pos w
  have hu : (‖d‖⁻¹ • d) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hv : ((-‖d‖⁻¹) • d) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, norm_inv, norm_norm,
      inv_mul_cancel₀ hn]
  refine ⟨⟨_, hu⟩, ⟨_, hv⟩, ?_, ?_⟩
  · rw [residual_eq]
    show 0 < (2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ d (‖d‖⁻¹ • d) / w.c
    rw [inner_unit_pos d hn]
    exact div_pos (mul_pos hK hdpos) w.hc
  · rw [residual_eq]
    show (2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ d ((-‖d‖⁻¹) • d) / w.c < 0
    rw [inner_unit_neg d hn]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK (neg_lt_zero.mpr hdpos)) w.hc

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, m, hn, hm⟩
  rw [residual_eq] at hn
  simp [mkWorld] at hn

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w h heq
  obtain ⟨n, m, hn, hm⟩ := h
  rw [residual_eq, heq, sub_self, inner_zero_left] at hn
  simp at hn
