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
/-- The number counts predicted from the CMB map by the Ellis–Baldwin relation,
assuming matter shares the CMB rest frame. -/
def ebPrediction (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Somewhere on the sky the observed source counts differ from the CMB-based prediction. -/
def Result (w : World) : Prop := ∃ n : S2, w.counts n ≠ ebPrediction w n

-- @@ Proof
lemma key (w : World) (n : S2) :
    w.counts n = ebPrediction w n ↔
      @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        = @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) := by
  have hK : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
    linarith
  have hT : w.cmbTemp n / w.T0 - 1
      = @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.cmb_kinematic n, mul_div_cancel_left₀ _ (ne_of_gt w.hT0)]
    ring
  rw [w.counts_ellisBaldwin n]
  unfold ebPrediction
  rw [hT]
  constructor
  · intro h
    have h1 : (w.nbar * (2 + w.x * (1 + w.alpha)) / w.c) *
        (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
          - @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact absurd h0 (ne_of_gt (div_pos (mul_pos w.hnbar hK) w.hc))
    · exact sub_eq_zero.mp h0
  · intro h
    linear_combination (w.nbar * (2 + w.x * (1 + w.alpha)) / w.c) * h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  by_contra h
  have hall : ∀ n : S2, w.counts n = ebPrediction w n := fun n => by
    by_contra hn
    exact h ⟨n, hn⟩
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.mpr hw
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
  have hu : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn]
  have hmem : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.mpr hu
  have h2 := (key w ⟨_, hmem⟩).mp (hall ⟨_, hmem⟩)
  have h2' : @inner ℝ _ _ w.vMat (‖d‖⁻¹ • d) = @inner ℝ _ _ w.vCMB (‖d‖⁻¹ • d) := h2
  have h3 : @inner ℝ _ _ (w.vMat - w.vCMB) (‖d‖⁻¹ • d) = 0 := by
    rw [inner_sub_left, h2', sub_self]
  rw [← hd, inner_smul_right, real_inner_self_eq_norm_sq] at h3
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hdn, one_mul] at h3
  exact hdn h3

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, hn⟩
  exact hn ((key _ n).mpr rfl)

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, hn⟩ heq
  exact hn ((key w n).mpr (by rw [heq]))
