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
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- There is a uniform floor `δ > 0`: whatever trial velocity `u` is used to remove a kinematic
dipole from both maps, some direction keeps a CMB residual of size at least `δ` or a count
residual of size at least `ebAmp w * δ`. -/
def Result (w : World) : Prop :=
  ∃ δ > 0, ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |w.cmbTemp n / w.T0 - 1
          - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c| ∨
    ebAmp w * δ ≤ |w.counts n / w.nbar - 1
          - ebAmp w * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c|

-- @@ Proof
lemma exists_dir (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    ∃ n : S2, @inner ℝ _ _ w (n : EuclideanSpace ℝ (Fin 3)) = ‖w‖ := by
  have hn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨⟨(‖w‖⁻¹ : ℝ) • w, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn0]
  · show @inner ℝ _ _ w ((‖w‖⁻¹ : ℝ) • w) = ‖w‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hc := w.hc
  have hΔ : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hH)
  have hA : 0 < ebAmp w := by
    unfold ebAmp
    have := mul_pos w.hx (by linarith [w.halpha] : (0 : ℝ) < 1 + w.alpha)
    linarith
  refine ⟨‖w.vMat - w.vCMB‖ / (2 * w.c), div_pos hΔ (by linarith), ?_⟩
  intro u
  have tri : ‖w.vMat - w.vCMB‖ ≤ ‖w.vMat - u‖ + ‖w.vCMB - u‖ := by
    calc ‖w.vMat - w.vCMB‖ = ‖(w.vMat - u) - (w.vCMB - u)‖ := by congr 1; abel
      _ ≤ ‖w.vMat - u‖ + ‖w.vCMB - u‖ := norm_sub_le _ _
  by_cases h1 : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vCMB - u‖
  · have hne : w.vCMB - u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    obtain ⟨n, hn⟩ := exists_dir _ hne
    refine ⟨n, Or.inl ?_⟩
    have key : w.cmbTemp n / w.T0 - 1
        - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c = ‖w.vCMB - u‖ / w.c := by
      rw [w.cmb_kinematic n, mul_div_cancel_left₀ _ w.hT0.ne', ← hn, inner_sub_left]
      ring
    rw [key, abs_of_nonneg (div_nonneg (norm_nonneg _) hc.le)]
    calc ‖w.vMat - w.vCMB‖ / (2 * w.c) = (‖w.vMat - w.vCMB‖ / 2) * w.c⁻¹ := by ring
      _ ≤ ‖w.vCMB - u‖ * w.c⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hc.le)
      _ = ‖w.vCMB - u‖ / w.c := by ring
  · have h2 : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vMat - u‖ := by
      have := not_le.mp h1
      linarith
    have hne : w.vMat - u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h2
      linarith
    obtain ⟨n, hn⟩ := exists_dir _ hne
    refine ⟨n, Or.inr ?_⟩
    have key : w.counts n / w.nbar - 1
        - ebAmp w * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c
        = ebAmp w * ‖w.vMat - u‖ / w.c := by
      rw [w.counts_ellisBaldwin n, mul_div_cancel_left₀ _ w.hnbar.ne', ← hn, inner_sub_left]
      unfold ebAmp
      ring
    rw [key, abs_of_nonneg (div_nonneg (mul_nonneg hA.le (norm_nonneg _)) hc.le)]
    calc ebAmp w * (‖w.vMat - w.vCMB‖ / (2 * w.c))
        = (ebAmp w * (‖w.vMat - w.vCMB‖ / 2)) * w.c⁻¹ := by ring
      _ ≤ (ebAmp w * ‖w.vMat - u‖) * w.c⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA.le)
            (inv_nonneg.mpr hc.le)
      _ = ebAmp w * ‖w.vMat - u‖ / w.c := by ring

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨n, hn⟩ := h 0
  rcases hn with h1 | h1
  · norm_num [mkWorld] at h1 <;> linarith
  · norm_num [mkWorld, ebAmp] at h1 <;> linarith
