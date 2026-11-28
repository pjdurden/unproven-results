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
/-- Source counts minus the kinematic Ellis–Baldwin dipole predicted from the CMB velocity. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) *
    @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- The residual sky has a unique direction of strictly maximal source excess. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∀ m : S2, m ≠ n → residual w m < residual w n

-- @@ Proof
lemma residual_eq (w : World) (m : S2) :
    residual w m = w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat - w.vCMB) (m : EuclideanSpace ℝ (Fin 3)) := by
  unfold residual
  rw [w.counts_ellisBaldwin m, inner_sub_left]
  ring

lemma not_result_of_zero (w : World) (hz : ∀ k : S2, residual w k = 0) : ¬ Result w := by
  rintro ⟨n, hn⟩
  have hn1 : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  let m : S2 := ⟨-(n : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact hn1⟩
  have hmn : m ≠ n := by
    intro h
    have h' : -(n : EuclideanSpace ℝ (Fin 3)) = n := congrArg Subtype.val h
    have h2 := congrArg (fun v => @inner ℝ _ _ v (n : EuclideanSpace ℝ (Fin 3))) h'
    simp only [inner_neg_left, real_inner_self_eq_norm_sq, hn1] at h2
    norm_num at h2
  have := hn m hmn
  rw [hz, hz] at this
  exact lt_irrefl _ this

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨u, hu_def⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), u = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hu : u ≠ 0 := by rw [hu_def]; exact sub_ne_zero.mpr hw
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hD : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (by linarith [w.halpha] : (0 : ℝ) < 1 + w.alpha)
    linarith
  have hK : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c :=
    div_pos (mul_pos w.hnbar hD) w.hc
  refine ⟨⟨‖u‖⁻¹ • u, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu]
  · intro m hm
    rw [residual_eq, residual_eq, ← hu_def]
    refine mul_lt_mul_of_pos_left ?_ hK
    show @inner ℝ _ _ u (m : EuclideanSpace ℝ (Fin 3)) < @inner ℝ _ _ u (‖u‖⁻¹ • u)
    have hm1 : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    have h0 : @inner ℝ _ _ u (‖u‖⁻¹ • u) = ‖u‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnu, one_mul]
    rw [h0]
    rcases (real_inner_le_norm u (m : EuclideanSpace ℝ (Fin 3))).lt_or_eq with h | h
    · rwa [hm1, mul_one] at h
    · exfalso
      apply hm
      have h2 := inner_eq_norm_mul_iff_real.mp h
      rw [hm1, one_smul] at h2
      apply Subtype.ext
      show (m : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u
      calc (m : EuclideanSpace ℝ (Fin 3))
          = ‖u‖⁻¹ • (‖u‖ • (m : EuclideanSpace ℝ (Fin 3))) := by
            rw [smul_smul, inv_mul_cancel₀ hnu, one_smul]
        _ = ‖u‖⁻¹ • u := by rw [← h2]

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  apply not_result_of_zero
  intro k
  rw [residual_eq]
  simp [mkWorld]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  unfold Hypothesis
  intro hEq
  apply not_result_of_zero w _ hR
  intro k
  rw [residual_eq, hEq, sub_self, inner_zero_left, mul_zero]
