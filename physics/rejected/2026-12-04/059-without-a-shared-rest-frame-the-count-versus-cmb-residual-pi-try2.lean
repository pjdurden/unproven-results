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
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Observable residual: normalised source counts minus the Ellis–Baldwin prediction
built from the CMB temperature map. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

/-- The residual sky has a unique strict maximum direction `n`, and it vanishes exactly
on the great circle orthogonal to `n`: a pure dipole with a single preferred axis. -/
def Result (w : World) : Prop :=
  ∃ n : S2, (∀ m : S2, m ≠ n → residual w m < residual w n) ∧
    (∀ m : S2, residual w m = 0 ↔ @inner ℝ _ _ (n : E3) (m : E3) = 0)

-- @@ Proof
lemma residual_eq (w : World) (m : S2) :
    residual w m =
      (2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ (w.vMat - w.vCMB) (m : E3) / w.c := by
  have hn : w.nbar ≠ 0 := w.hnbar.ne'
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  have e1 : ∀ X : ℝ, w.nbar * X / w.nbar = X := fun X => by
    first
      | exact mul_div_cancel_left₀ X hn
      | (field_simp; ring)
      | field_simp
  have e2 : ∀ X : ℝ, w.T0 * X / w.T0 = X := fun X => by
    first
      | exact mul_div_cancel_left₀ X hT
      | (field_simp; ring)
      | field_simp
  have hs : @inner ℝ _ _ (w.vMat - w.vCMB) (m : E3)
      = @inner ℝ _ _ w.vMat (m : E3) - @inner ℝ _ _ w.vCMB (m : E3) := by
    rw [inner_sub_left]
  unfold residual
  rw [w.counts_ellisBaldwin m, w.cmb_kinematic m, e1, e2, hs]
  ring

lemma exists_other (n : S2) : ∃ m : S2, m ≠ n := by
  refine ⟨⟨-(n : E3), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp n.2
  · intro h
    have hv : -(n : E3) = (n : E3) := congrArg Subtype.val h
    have h3 : (n : E3) + (n : E3) = 0 := by
      calc (n : E3) + (n : E3) = -(n : E3) + (n : E3) := by rw [hv]
        _ = 0 := by simp
    have h4 := congrArg norm h3
    rw [← two_smul ℝ (n : E3), norm_smul, mem_sphere_zero_iff_norm.mp n.2, norm_zero,
      Real.norm_eq_abs] at h4
    norm_num at h4

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hK : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (show (0 : ℝ) < 1 + w.alpha by linarith [w.halpha])
    linarith
  have hd : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr hw
  have hdn : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hd
  obtain ⟨n0, hn0⟩ : ∃ n0 : S2, (n0 : E3) = ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) :=
    ⟨⟨‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hdn.ne']⟩, rfl⟩
  have key : ∀ m : S2, @inner ℝ _ _ (w.vMat - w.vCMB) (m : E3)
      = ‖w.vMat - w.vCMB‖ * @inner ℝ _ _ (n0 : E3) (m : E3) := by
    intro m
    rw [hn0, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hdn.ne', one_mul]
  have inner_n0_lt : ∀ m : S2, m ≠ n0 → @inner ℝ _ _ (n0 : E3) (m : E3) < 1 := by
    intro m hm
    have hne : (m : E3) - (n0 : E3) ≠ 0 := sub_ne_zero.mpr (fun h => hm (Subtype.ext h))
    have hpos : 0 < ‖(m : E3) - (n0 : E3)‖ := norm_pos_iff.mpr hne
    have h1 : ‖(m : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    have h2 : ‖(n0 : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp n0.2
    have hs := norm_sub_sq_real (m : E3) (n0 : E3)
    rw [h1, h2, one_pow] at hs
    have hsq := pow_pos hpos 2
    have hc := real_inner_comm (m : E3) (n0 : E3)
    linarith
  have h0 : @inner ℝ _ _ (n0 : E3) (n0 : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n0.2, one_pow]
  refine ⟨n0, ?_, ?_⟩
  · intro m hm
    rw [residual_eq, residual_eq, key m, key n0, h0]
    have hlt := inner_n0_lt m hm
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hdn) hK) (inv_pos.mpr w.hc)
  · intro m
    rw [residual_eq, key m]
    constructor
    · intro h
      rcases div_eq_zero_iff.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hK.ne'
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 hdn.ne'
          · exact h3
      · exact absurd h1 w.hc.ne'
    · intro h
      rw [h, mul_zero, mul_zero, zero_div]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n, hmax, -⟩
  unfold Hypothesis
  intro heq
  obtain ⟨m, hm⟩ := exists_other n
  have h := hmax m hm
  rw [residual_eq, residual_eq, heq, sub_self] at h
  simp at h

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, fun hR => (reverse _ hR) rfl⟩
