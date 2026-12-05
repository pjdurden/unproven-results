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
/-- Shorthand for 3-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def Kfactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional misfit of the CMB map against a kinematic dipole from trial velocity `u`. -/
def cmbMisfit (w : World) (u : E3) (n : S2) : ℝ :=
  (w.cmbTemp n - w.T0 * (1 + @inner ℝ _ _ u (n : E3) / w.c)) / w.T0

/-- Misfit of the source counts against the Ellis–Baldwin dipole from the same trial
velocity `u`, normalised by `nbar` times the amplification factor. -/
def countMisfit (w : World) (u : E3) (n : S2) : ℝ :=
  (w.counts n - w.nbar * (1 + Kfactor w * @inner ℝ _ _ u (n : E3) / w.c)) /
    (w.nbar * Kfactor w)

/-- No single observer velocity fits both skies: there is a uniform positive floor ε
such that every trial velocity leaves an excess of at least ε, in some direction,
in the CMB map or in the source counts. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : E3, ∃ n : S2, ε ≤ cmbMisfit w u n ∨ ε ≤ countMisfit w u n

-- @@ Proof
lemma Kfactor_pos (w : World) : 0 < Kfactor w := by
  unfold Kfactor
  have h1 : 0 < 1 + w.alpha := by linarith [w.halpha]
  have h2 : 0 < w.x * (1 + w.alpha) := mul_pos w.hx h1
  linarith

lemma cmbMisfit_eq (w : World) (u : E3) (n : S2) :
    cmbMisfit w u n = @inner ℝ _ _ (w.vCMB - u) (n : E3) / w.c := by
  unfold cmbMisfit
  rw [w.cmb_kinematic n, inner_sub_left, div_eq_iff w.hT0.ne']
  ring

lemma countMisfit_eq (w : World) (u : E3) (n : S2) :
    countMisfit w u n = @inner ℝ _ _ (w.vMat - u) (n : E3) / w.c := by
  have hK : Kfactor w ≠ 0 := (Kfactor_pos w).ne'
  have hne : w.nbar * Kfactor w ≠ 0 := mul_ne_zero w.hnbar.ne' hK
  unfold countMisfit
  rw [w.counts_ellisBaldwin n, inner_sub_left, div_eq_iff hne]
  unfold Kfactor
  ring

lemma exists_dir (a : E3) (ha : a ≠ 0) : ∃ n : S2, @inner ℝ _ _ a (n : E3) = ‖a‖ := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨⟨‖a‖⁻¹ • a, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]

lemma floor_step (w : World) (a : E3) (d : ℝ) (hd : 0 < d) (ha : d / 2 ≤ ‖a‖) :
    ∃ n : S2, d / (2 * w.c) ≤ @inner ℝ _ _ a (n : E3) / w.c := by
  have hne : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha
    linarith
  obtain ⟨n, hn⟩ := exists_dir a hne
  refine ⟨n, ?_⟩
  rw [hn]
  calc d / (2 * w.c) = (d / 2) * w.c⁻¹ := by ring
    _ ≤ ‖a‖ * w.c⁻¹ := mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr w.hc.le)
    _ = ‖a‖ / w.c := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hd : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨‖w.vMat - w.vCMB‖ / (2 * w.c), div_pos hd (by linarith [w.hc]), ?_⟩
  intro u
  have htri : ‖w.vMat - w.vCMB‖ ≤ ‖w.vMat - u‖ + ‖w.vCMB - u‖ := by
    calc ‖w.vMat - w.vCMB‖ ≤ ‖w.vMat - u‖ + ‖u - w.vCMB‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖w.vMat - u‖ + ‖w.vCMB - u‖ := by rw [norm_sub_rev u]
  by_cases hcase : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vCMB - u‖
  · obtain ⟨n, hn⟩ := floor_step w (w.vCMB - u) _ hd hcase
    exact ⟨n, Or.inl (by rw [cmbMisfit_eq]; exact hn)⟩
  · have h2 : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vMat - u‖ := by
      push_neg at hcase
      linarith
    obtain ⟨n, hn⟩ := floor_step w (w.vMat - u) _ hd h2
    exact ⟨n, Or.inr (by rw [countMisfit_eq]; exact hn)⟩

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨ε, hε, hall⟩
  obtain ⟨n, hn⟩ := hall 0
  rw [cmbMisfit_eq, countMisfit_eq] at hn
  rcases hn with hn | hn <;> simp [mkWorld] at hn <;> linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR heq
  obtain ⟨ε, hε, hall⟩ := hR
  obtain ⟨n, hn⟩ := hall w.vCMB
  rw [cmbMisfit_eq, countMisfit_eq, heq] at hn
  rcases hn with hn | hn <;> simp at hn <;> linarith
