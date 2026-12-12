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
/-- A direction of an orthonormal triad, as a point of the celestial sphere. -/
def axis (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : S2 :=
  ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩

/-- Velocity-equivalent CMB anisotropy read off the temperature map. -/
def betaCMB (w : World) (n : S2) : ℝ := w.cmbTemp n / w.T0 - 1

/-- Velocity-equivalent count anisotropy read off the source counts. -/
def betaMat (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) / (2 + w.x * (1 + w.alpha))

/-- Discrepancy between the two skies in direction `n`. -/
def gap (w : World) (n : S2) : ℝ := betaMat w n - betaCMB w n

/-- Every orthonormal triad of sky directions sees the same total squared discrepancy,
and that total is strictly positive. -/
def Result (w : World) : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∑ i, (gap w (axis b i)) ^ 2 = D

-- @@ Proof
theorem gap_eq (w : World) (n : S2) :
    gap w n = @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hxa : 0 < w.x * (1 + w.alpha) := mul_pos w.hx (by linarith [w.halpha])
  have hK : (2 + w.x * (1 + w.alpha)) ≠ 0 := by linarith
  have hc : w.c ≠ 0 := w.hc.ne'
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  have hn : w.nbar ≠ 0 := w.hnbar.ne'
  unfold gap betaMat betaCMB
  rw [w.cmb_kinematic, w.counts_ellisBaldwin, inner_sub_left]
  field_simp
  ring

theorem gap_sq_axis (w : World)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    (gap w (axis b i)) ^ 2 =
      @inner ℝ _ _ (w.vMat - w.vCMB) (b i) * @inner ℝ _ _ (w.vMat - w.vCMB) (b i) / w.c ^ 2 := by
  have e : gap w (axis b i) = @inner ℝ _ _ (w.vMat - w.vCMB) (b i) / w.c := gap_eq w (axis b i)
  rw [e, div_pow]
  ring

theorem sum_sq_inner (Δ : EuclideanSpace ℝ (Fin 3))
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∑ i, @inner ℝ _ _ Δ (b i) * @inner ℝ _ _ Δ (b i) = ‖Δ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner Δ Δ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm Δ (b i)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hΔ : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hpos : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hΔ
  refine ⟨‖w.vMat - w.vCMB‖ ^ 2 / w.c ^ 2, div_pos (pow_pos hpos 2) (pow_pos w.hc 2), ?_⟩
  intro b
  rw [Finset.sum_congr rfl (fun i _ => gap_sq_axis w b i), ← Finset.sum_div,
    sum_sq_inner]

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨D, hD, h⟩
  have hs := h (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hz : ∀ i, gap (mkWorld 0 0 hC hC) (axis (EuclideanSpace.basisFun (Fin 3) ℝ) i) = 0 := by
    intro i
    rw [gap_eq]
    simp [mkWorld]
  rw [Finset.sum_eq_zero (fun i _ => by simp [hz i])] at hs
  linarith
