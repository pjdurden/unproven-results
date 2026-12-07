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
/-- Fractional CMB temperature anisotropy in direction `n`, as seen (to first order in v/c)
by an observer moving with velocity `v` relative to us. -/
def cmbAniso (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (w.cmbTemp n / w.T0 - 1) + @inner ℝ _ _ v (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source-count anisotropy in direction `n`, divided by the Ellis–Baldwin
amplification `2 + x(1+α)`, as seen by an observer moving with velocity `v` relative to us. -/
def matAniso (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) / (2 + w.x * (1 + w.alpha))
    + @inner ℝ _ _ v (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a positive amount of anisotropy that no change of observer velocity removes:
every observer finds sky directions where the CMB dipole plus the normalised count dipole
is at least `δ`. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ∃ n m : S2,
    δ ≤ cmbAniso w v n + matAniso w v m

-- @@ Proof
lemma cmb_eq (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    cmbAniso w v n
      = @inner ℝ _ _ (w.vCMB + v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold cmbAniso
  rw [w.cmb_kinematic n, inner_add_left]
  have h1 : w.T0 * (1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c) / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [div_eq_iff w.hT0.ne']; ring
  rw [h1, add_div]
  ring

lemma mat_eq (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    matAniso w v n
      = @inner ℝ _ _ (w.vMat + v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hA : 0 < 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (show (0:ℝ) < 1 + w.alpha by linarith [w.halpha])
    linarith
  unfold matAniso
  rw [w.counts_ellisBaldwin n, inner_add_left]
  have h1 : w.nbar * (1 + (2 + w.x * (1 + w.alpha))
        * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c) / w.nbar
      = 1 + (2 + w.x * (1 + w.alpha))
        * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [div_eq_iff w.hnbar.ne']; ring
  rw [h1]
  have h2 : (1 + (2 + w.x * (1 + w.alpha))
        * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c - 1)
        / (2 + w.x * (1 + w.alpha))
      = @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [div_eq_iff hA.ne']; ring
  rw [h2, add_div]

lemma exists_unit (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3)) = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    · rw [inner_zero_left, norm_zero]
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    refine ⟨⟨‖a‖⁻¹ • a, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hu : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨‖w.vMat - w.vCMB‖ / w.c, div_pos hu w.hc, ?_⟩
  intro v
  obtain ⟨n, hn⟩ := exists_unit (w.vCMB + v)
  obtain ⟨m, hm⟩ := exists_unit (w.vMat + v)
  refine ⟨n, m, ?_⟩
  rw [cmb_eq, mat_eq, hn, hm, ← add_div]
  have hle : ‖w.vMat - w.vCMB‖ ≤ ‖w.vCMB + v‖ + ‖w.vMat + v‖ := by
    calc ‖w.vMat - w.vCMB‖ = ‖(w.vMat + v) - (w.vCMB + v)‖ := by congr 1; abel
      _ ≤ ‖w.vMat + v‖ + ‖w.vCMB + v‖ := norm_sub_le _ _
      _ = ‖w.vCMB + v‖ + ‖w.vMat + v‖ := add_comm _ _
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr w.hc.le)

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨δ, hδ, hall⟩
  obtain ⟨n, m, h⟩ := hall 0
  rw [cmb_eq, mat_eq] at h
  have e1 : (mkWorld 0 0 hC hC).vCMB = 0 := rfl
  have e2 : (mkWorld 0 0 hC hC).vMat = 0 := rfl
  simp only [e1, e2, add_zero, inner_zero_left, zero_div] at h
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR heq
  obtain ⟨δ, hδ, hall⟩ := hR
  obtain ⟨n, m, h⟩ := hall (-w.vCMB)
  rw [cmb_eq, mat_eq, heq] at h
  simp only [add_neg_cancel, inner_zero_left, zero_div, add_zero] at h
  linarith
