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

/-- There is a pole `e` such that the counts exceed the CMB-kinematic prediction exactly on the
open hemisphere centred on `e`, and the excess is largest at `e`. -/
def Result (w : World) : Prop :=
  ∃ e : S2, ∀ n : S2,
    (kinPred w n < w.counts n ↔
      0 < @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))) ∧
    w.counts n - kinPred w n ≤ w.counts e - kinPred w e

-- @@ Proof
lemma resid_eq (w : World) (n : S2) :
    w.counts n - kinPred w n =
      w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
        @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  rw [kinPred, w.counts_ellisBaldwin n, w.cmb_kinematic n, inner_sub_left,
    mul_div_cancel_left₀ _ hT]
  ring

lemma norm_S2 (n : S2) : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.2

lemma no_result_of_eq (w : World) (h : w.vMat = w.vCMB) : ¬ Result w := by
  rintro ⟨e, he⟩
  have h0 : w.counts e - kinPred w e = 0 := by
    rw [resid_eq, h, sub_self, inner_zero_left, mul_zero]
  have hee : 0 < @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3)) := by
    rw [real_inner_self_eq_norm_sq, norm_S2 e]; norm_num
  have := ((he e).1).mpr hee
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hd0 : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hdn : ‖w.vMat - w.vCMB‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
  have hdpos : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hd0
  have hmem : ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn]
  let e : S2 := ⟨‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB), hmem⟩
  have hecoe : (e : EuclideanSpace ℝ (Fin 3)) =
      ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) := rfl
  have hKpos : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (by linarith [w.halpha] : (0 : ℝ) < 1 + w.alpha)
    linarith
  have hA : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c :=
    div_pos (mul_pos w.hnbar hKpos) w.hc
  have hC : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c * ‖w.vMat - w.vCMB‖ :=
    mul_pos hA hdpos
  have hmul : ‖w.vMat - w.vCMB‖ * ‖w.vMat - w.vCMB‖⁻¹ = 1 := mul_inv_cancel₀ hdn
  have key : ∀ n : S2, w.counts n - kinPred w n =
      (w.nbar * (2 + w.x * (1 + w.alpha)) / w.c * ‖w.vMat - w.vCMB‖) *
        @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3)) := by
    intro n
    rw [resid_eq, hecoe, real_inner_smul_left]
    linear_combination (-(w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)))) * hmul
  refine ⟨e, fun n => ⟨?_, ?_⟩⟩
  · rw [show (kinPred w n < w.counts n) ↔ 0 < w.counts n - kinPred w n from sub_pos.symm,
      key n]
    constructor
    · intro hpos
      by_contra hn
      push_neg at hn
      nlinarith
    · intro hpos
      exact mul_pos hC hpos
  · rw [key n, key e]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
        ≤ ‖(e : EuclideanSpace ℝ (Fin 3))‖ * ‖(n : EuclideanSpace ℝ (Fin 3))‖ :=
          real_inner_le_norm _ _
      _ = 1 := by rw [norm_S2 e, norm_S2 n, one_mul]
      _ = @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3)) := by
          rw [real_inner_self_eq_norm_sq, norm_S2 e]; norm_num

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, no_result_of_eq _ rfl⟩

theorem reverse : ∀ w : World, Result w → Hypothesis w :=
  fun w hr h => no_result_of_eq w h hr
