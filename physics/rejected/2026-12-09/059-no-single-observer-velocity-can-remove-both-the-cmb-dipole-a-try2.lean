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
/-- Fractional CMB temperature anisotropy left after removing the kinematic Doppler
dipole of a trial observer velocity `u`. -/
def dT (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n / w.T0 - 1 - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source-count anisotropy left after removing the Ellis–Baldwin dipole of a
trial observer velocity `u`. -/
def dN (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1
    - (2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a uniform floor `ε > 0`: for every trial observer velocity, some direction
retains a CMB or number-count anisotropy of size at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2, ε ≤ |dT w u n| ∨ ε ≤ |dN w u n|

-- @@ Proof
theorem dT_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    dT w u n = @inner ℝ _ _ (w.vCMB - u) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  have key : w.cmbTemp n / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.cmb_kinematic n]
    first
      | exact mul_div_cancel_left₀ _ hT
      | field_simp
  unfold dT
  rw [key, inner_sub_left]
  ring

theorem dN_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    dN w u n = (2 + w.x * (1 + w.alpha))
      * @inner ℝ _ _ (w.vMat - u) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hN : w.nbar ≠ 0 := w.hnbar.ne'
  have key : w.counts n / w.nbar
      = 1 + (2 + w.x * (1 + w.alpha))
        * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    rw [w.counts_ellisBaldwin n]
    first
      | exact mul_div_cancel_left₀ _ hN
      | field_simp
  unfold dN
  rw [key, inner_sub_left]
  ring

theorem exists_dir (a : EuclideanSpace ℝ (Fin 3)) (ha : a ≠ 0) :
    ∃ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3)) = ‖a‖ := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hmem : (‖a‖⁻¹ • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    first
      | rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna]
      | simp [norm_smul, hna]
  refine ⟨⟨‖a‖⁻¹ • a, hmem⟩, ?_⟩
  show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
  first
    | rw [inner_smul_right]
    | rw [real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hna, one_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hDpos : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hc := w.hc
  have hK : (1 : ℝ) ≤ 2 + w.x * (1 + w.alpha) := by
    have := mul_pos w.hx (add_pos one_pos w.halpha)
    linarith
  refine ⟨‖w.vMat - w.vCMB‖ / (2 * w.c), div_pos hDpos (mul_pos two_pos hc), ?_⟩
  intro u
  have htri : ‖w.vMat - w.vCMB‖ ≤ ‖w.vCMB - u‖ + ‖w.vMat - u‖ := by
    have h1 : w.vMat - w.vCMB = (w.vMat - u) - (w.vCMB - u) := by abel
    rw [h1]
    exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  by_cases hA : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vCMB - u‖
  · have hne : w.vCMB - u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hA
      linarith
    obtain ⟨n, hn⟩ := exists_dir _ hne
    refine ⟨n, Or.inl ?_⟩
    rw [dT_eq, hn]
    refine le_trans ?_ (le_abs_self _)
    calc ‖w.vMat - w.vCMB‖ / (2 * w.c) = (‖w.vMat - w.vCMB‖ / 2) * w.c⁻¹ := by ring
      _ ≤ ‖w.vCMB - u‖ * w.c⁻¹ := mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hc.le)
      _ = ‖w.vCMB - u‖ / w.c := by ring
  · have hA' := not_le.mp hA
    have hB : ‖w.vMat - w.vCMB‖ / 2 ≤ ‖w.vMat - u‖ := by linarith
    have hne : w.vMat - u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hB
      linarith
    obtain ⟨n, hn⟩ := exists_dir _ hne
    refine ⟨n, Or.inr ?_⟩
    have hle : ‖w.vMat - w.vCMB‖ / 2 ≤ (2 + w.x * (1 + w.alpha)) * ‖w.vMat - u‖ :=
      le_trans hB (le_mul_of_one_le_left (norm_nonneg _) hK)
    rw [dN_eq, hn]
    refine le_trans ?_ (le_abs_self _)
    calc ‖w.vMat - w.vCMB‖ / (2 * w.c) = (‖w.vMat - w.vCMB‖ / 2) * w.c⁻¹ := by ring
      _ ≤ ((2 + w.x * (1 + w.alpha)) * ‖w.vMat - u‖) * w.c⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hc.le)
      _ = (2 + w.x * (1 + w.alpha)) * ‖w.vMat - u‖ / w.c := by ring

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨n, hn⟩ := h 0
  have h1 : dT (mkWorld 0 0 hC hC) 0 n = 0 := by
    rw [dT_eq]
    simp [mkWorld]
  have h2 : dN (mkWorld 0 0 hC hC) 0 n = 0 := by
    rw [dN_eq]
    simp [mkWorld]
  rw [h1, h2, abs_zero, or_self] at hn
  linarith
