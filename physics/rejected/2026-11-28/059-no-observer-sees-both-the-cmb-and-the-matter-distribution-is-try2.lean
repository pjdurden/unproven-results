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
/-- CMB temperature seen by an observer moving with velocity `v` relative to us
(first-order velocity addition). -/
def observerTemp (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer moving with velocity `v` relative to us
(first-order Ellis–Baldwin effect). -/
def observerCounts (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) *
    @inner ℝ _ _ (w.vMat - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- A uniform anisotropy floor: every observer, whatever their velocity, sees a fractional
anisotropy of at least `δ` in the CMB or in the source counts. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |observerTemp w v n / w.T0 - 1| ∨ δ ≤ |observerCounts w v n / w.nbar - 1|

-- @@ Proof
lemma exists_unit_inner_eq_norm (a : EuclideanSpace ℝ (Fin 3)) (ha : a ≠ 0) :
    ∃ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3)) = ‖a‖ := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hmem : (‖a‖⁻¹ • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna]
  refine ⟨⟨‖a‖⁻¹ • a, hmem⟩, ?_⟩
  show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hna, one_mul]

lemma obsTemp_frac (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    observerTemp w v n / w.T0 - 1
      = @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold observerTemp
  rw [mul_div_cancel_left₀ _ w.hT0.ne']
  ring

lemma obsCounts_frac (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    observerCounts w v n / w.nbar - 1
      = (2 + w.x * (1 + w.alpha)) *
          @inner ℝ _ _ (w.vMat - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold observerCounts
  rw [mul_div_cancel_left₀ _ w.hnbar.ne']
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hd0 : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hc := w.hc
  refine ⟨‖w.vMat - w.vCMB‖ / (2 * w.c), div_pos hd0 (by linarith), ?_⟩
  intro v
  have htri : ‖w.vMat - w.vCMB‖ ≤ ‖w.vCMB - v‖ + ‖w.vMat - v‖ := by
    have e : w.vMat - w.vCMB = (w.vMat - v) - (w.vCMB - v) := by abel
    rw [e]
    calc ‖(w.vMat - v) - (w.vCMB - v)‖ ≤ ‖w.vMat - v‖ + ‖w.vCMB - v‖ := norm_sub_le _ _
      _ = ‖w.vCMB - v‖ + ‖w.vMat - v‖ := add_comm _ _
  by_cases hA : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vCMB - v‖
  · have hne : w.vCMB - v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hA
      linarith
    obtain ⟨n, hn⟩ := exists_unit_inner_eq_norm _ hne
    refine ⟨n, Or.inl ?_⟩
    rw [obsTemp_frac, hn, abs_of_nonneg (div_nonneg (norm_nonneg _) hc.le)]
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith [mul_le_mul_of_nonneg_right hA hc.le]
  · have hB : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vMat - v‖ := by
      have := not_le.mp hA
      linarith
    have hne : w.vMat - v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hB
      linarith
    obtain ⟨n, hn⟩ := exists_unit_inner_eq_norm _ hne
    have hK2 : 2 ≤ 2 + w.x * (1 + w.alpha) := by
      have := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
      linarith
    refine ⟨n, Or.inr ?_⟩
    rw [obsCounts_frac, hn,
      abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hc.le)]
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith [mul_le_mul_of_nonneg_right hB hc.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hK2) (norm_nonneg (w.vMat - v))) hc.le,
      mul_nonneg (norm_nonneg (w.vMat - v)) hc.le]

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨δ, hδ, hall⟩
  obtain ⟨n, hn⟩ := hall 0
  have e1 : (mkWorld 0 0 hC hC).vCMB = 0 := rfl
  have e2 : (mkWorld 0 0 hC hC).vMat = 0 := rfl
  rcases hn with hn | hn
  · rw [obsTemp_frac, e1, sub_zero, inner_zero_left, zero_div, abs_zero] at hn
    linarith
  · rw [obsCounts_frac, e2, sub_zero, inner_zero_left, mul_zero, zero_div, abs_zero] at hn
    linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨δ, hδ, hall⟩ heq
  obtain ⟨n, hn⟩ := hall w.vCMB
  rcases hn with hn | hn
  · rw [obsTemp_frac, sub_self, inner_zero_left, zero_div, abs_zero] at hn
    linarith
  · rw [obsCounts_frac, heq, sub_self, inner_zero_left, mul_zero, zero_div, abs_zero] at hn
    linarith
