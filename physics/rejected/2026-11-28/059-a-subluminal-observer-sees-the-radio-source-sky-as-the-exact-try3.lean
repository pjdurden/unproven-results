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
def ebK (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer moving with velocity `v` relative to us
(first-order velocity addition). -/
def observerTemp (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer moving with velocity `v` relative to us
(first-order Ellis–Baldwin effect). -/
def observerCounts (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebK w * @inner ℝ _ _ (w.vMat - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Mirror observer: some subluminal observer sees the fractional count contrast equal to
minus the fractional CMB temperature contrast in every direction, while the CMB they see
is not isotropic. -/
def Result (w : World) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < w.c ∧
    (∀ n : S2, observerCounts w v n / w.nbar - 1 = -(observerTemp w v n / w.T0 - 1)) ∧
    ∃ n : S2, observerTemp w v n ≠ w.T0

-- @@ Proof
lemma ebK_pos (w : World) : 0 < ebK w := by
  unfold ebK
  have h1 := w.hx
  have h2 := w.halpha
  have : 0 < w.x * (1 + w.alpha) := mul_pos h1 (by linarith)
  linarith

lemma shared_fails (w : World) (h : w.vMat = w.vCMB) : ¬ Result w := by
  rintro ⟨v, -, hmir, n, hn⟩
  apply hn
  have hm := hmir n
  unfold observerCounts observerTemp at hm
  unfold observerTemp
  rw [h, mul_div_cancel_left₀ _ w.hnbar.ne', mul_div_cancel_left₀ _ w.hT0.ne'] at hm
  generalize @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) = a at hm ⊢
  have hK := ebK_pos w
  have h3 : (ebK w + 1) * (a / w.c) = 0 := by linear_combination hm
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · rw [div_eq_zero_iff] at h4
    rcases h4 with h5 | h5
    · rw [h5]; simp
    · exact absurd h5 w.hc.ne'

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hK := ebK_pos w
  have hK1 : (1 + ebK w) ≠ 0 := (show (0:ℝ) < 1 + ebK w by linarith).ne'
  have hs0 : 0 < 1 / (1 + ebK w) := div_pos one_pos (by linarith)
  have hs : 1 / (1 + ebK w) * (1 + ebK w) = 1 := one_div_mul_cancel hK1
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      v = (1 / (1 + ebK w)) • (w.vCMB + ebK w • w.vMat) := ⟨_, rfl⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv]
    calc ‖(1 / (1 + ebK w)) • (w.vCMB + ebK w • w.vMat)‖
        ≤ 1 / (1 + ebK w) * (‖w.vCMB‖ + ebK w * ‖w.vMat‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          calc ‖w.vCMB + ebK w • w.vMat‖ ≤ ‖w.vCMB‖ + ‖ebK w • w.vMat‖ := norm_add_le _ _
            _ = ‖w.vCMB‖ + ebK w * ‖w.vMat‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hK]
      _ < 1 / (1 + ebK w) * (w.c + ebK w * w.c) := by
          refine mul_lt_mul_of_pos_left ?_ hs0
          have := mul_lt_mul_of_pos_left w.hvMat hK
          linarith [w.hvCMB]
      _ = w.c := by
          linear_combination w.c * hs
  · intro n
    unfold observerCounts observerTemp
    rw [mul_div_cancel_left₀ _ w.hnbar.ne', mul_div_cancel_left₀ _ w.hT0.ne', hv]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    linear_combination (-(@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
      + ebK w * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))) / w.c) * hs
  · have hd : 0 < ‖w.vCMB - w.vMat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hH))
    let n : S2 := ⟨‖w.vCMB - w.vMat‖⁻¹ • (w.vCMB - w.vMat), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hd.ne']⟩
    have hdn : @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        - @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) = ‖w.vCMB - w.vMat‖ := by
      rw [← inner_sub_left]
      show @inner ℝ _ _ (w.vCMB - w.vMat)
        (‖w.vCMB - w.vMat‖⁻¹ • (w.vCMB - w.vMat)) = _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hd.ne', one_mul]
    refine ⟨n, ?_⟩
    unfold observerTemp
    rw [hv]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    generalize @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) = a at hdn ⊢
    generalize @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) = b at hdn ⊢
    intro heq
    have h2 : w.T0 * (1 / (1 + ebK w) * ebK w * (a - b) / w.c) = 0 := by
      linear_combination heq + (w.T0 * a / w.c) * hs
    have h3 : 0 < w.T0 * (1 / (1 + ebK w) * ebK w * (a - b) / w.c) :=
      mul_pos w.hT0 (div_pos (mul_pos (mul_pos hs0 hK) (by rw [hdn]; exact hd)) w.hc)
    linarith

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, shared_fails _ rfl⟩
