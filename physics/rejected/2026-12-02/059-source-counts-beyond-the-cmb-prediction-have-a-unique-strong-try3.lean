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
/-- Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ampEB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional count excess in direction `n`, minus the excess predicted by the Ellis–Baldwin
formula from the CMB temperature map if matter were at rest in the CMB frame. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - ampEB w * (w.cmbTemp n / w.T0 - 1)

/-- The residual has a unique strict maximum `n0` with positive value, and it reaches no
value as low as `-residual n0` except possibly at the antipode `-n0`. -/
def Result (w : World) : Prop :=
  ∃ n0 : S2, 0 < residual w n0 ∧
    (∀ n : S2, n ≠ n0 → residual w n < residual w n0) ∧
    (∀ n : S2, (n : EuclideanSpace ℝ (Fin 3)) ≠ -(n0 : EuclideanSpace ℝ (Fin 3)) →
      -residual w n0 < residual w n)

-- @@ Proof
lemma ampEB_pos (w : World) : 0 < ampEB w := by
  unfold ampEB
  have h := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
  linarith

lemma residual_eq (w : World) (n : S2) :
    residual w n = ampEB w / w.c *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) := by
  unfold residual ampEB
  rw [w.counts_ellisBaldwin n, w.cmb_kinematic n,
    mul_div_cancel_left₀ _ w.hnbar.ne', mul_div_cancel_left₀ _ w.hT0.ne', inner_sub_left]
  ring

lemma residual_zero_of_eq (w : World) (h : w.vMat = w.vCMB) (n : S2) :
    residual w n = 0 := by
  rw [residual_eq, h, sub_self, inner_zero_left, mul_zero]

lemma inner_lt_of_ne (d m : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0) (hm : ‖m‖ = 1)
    (hne : m ≠ ‖d‖⁻¹ • d) : @inner ℝ _ _ d m < ‖d‖ := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hu1 : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdpos.ne']
  have hinner : @inner ℝ _ _ m (‖d‖⁻¹ • d) = ‖d‖⁻¹ * @inner ℝ _ _ d m := by
    rw [real_inner_smul_right, real_inner_comm d m]
  have hsq : ‖m - ‖d‖⁻¹ • d‖ ^ 2 = 2 - 2 * @inner ℝ _ _ m (‖d‖⁻¹ • d) := by
    rw [norm_sub_sq_real, hm, hu1]; ring
  have hpos : 0 < ‖m - ‖d‖⁻¹ • d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h2 := pow_pos hpos 2
  have hlt1 : @inner ℝ _ _ m (‖d‖⁻¹ • d) < 1 := by linarith
  rw [hinner] at hlt1
  have h3 := mul_lt_mul_of_pos_left hlt1 hdpos
  rwa [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul, mul_one] at h3

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨d, hdd⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = w.vMat - w.vCMB := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hdd]; exact sub_ne_zero.2 hw
  have hr : ∀ n : S2, residual w n =
      ampEB w / w.c * @inner ℝ _ _ d (n : EuclideanSpace ℝ (Fin 3)) := by
    intro n; rw [residual_eq, hdd]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hu1 : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdpos.ne']
  have hk : 0 < ampEB w / w.c := div_pos (ampEB_pos w) w.hc
  have hval : @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hdpos.ne', one_mul]
  refine ⟨⟨‖d‖⁻¹ • d, mem_sphere_zero_iff_norm.2 hu1⟩, ?_, ?_, ?_⟩
  · rw [hr]
    show 0 < ampEB w / w.c * @inner ℝ _ _ d (‖d‖⁻¹ • d)
    rw [hval]
    exact mul_pos hk hdpos
  · intro n hn
    have hne : (n : EuclideanSpace ℝ (Fin 3)) ≠ ‖d‖⁻¹ • d := fun h => hn (Subtype.ext h)
    have hm : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 n.2
    have hlt := inner_lt_of_ne d _ hd0 hm hne
    rw [hr, hr]
    show ampEB w / w.c * @inner ℝ _ _ d (n : EuclideanSpace ℝ (Fin 3))
      < ampEB w / w.c * @inner ℝ _ _ d (‖d‖⁻¹ • d)
    rw [hval]
    exact mul_lt_mul_of_pos_left hlt hk
  · intro n hn
    have hne : -(n : EuclideanSpace ℝ (Fin 3)) ≠ ‖d‖⁻¹ • d := by
      intro h
      apply hn
      show (n : EuclideanSpace ℝ (Fin 3)) = -(‖d‖⁻¹ • d)
      rw [← h, neg_neg]
    have hm : ‖-(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 n.2
    have hlt := inner_lt_of_ne d _ hd0 hm hne
    rw [inner_neg_right] at hlt
    rw [hr, hr]
    show -(ampEB w / w.c * @inner ℝ _ _ d (‖d‖⁻¹ • d))
      < ampEB w / w.c * @inner ℝ _ _ d (n : EuclideanSpace ℝ (Fin 3))
    rw [hval]
    have h4 := mul_pos hk
      (by linarith : 0 < ‖d‖ + @inner ℝ _ _ d (n : EuclideanSpace ℝ (Fin 3)))
    rw [mul_add] at h4
    linarith

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n0, hpos, _, _⟩
  rw [residual_zero_of_eq _ rfl] at hpos
  exact lt_irrefl _ hpos

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨n0, hpos, _, _⟩ h
  rw [residual_zero_of_eq w h] at hpos
  exact lt_irrefl _ hpos
