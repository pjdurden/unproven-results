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

/-- Ellis–Baldwin amplification factor 2 + x(1+α). -/
def ebK (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional CMB temperature anisotropy in direction `n` seen by an observer moving with
velocity `u` relative to the reference observer (first order in v/c). -/
def cmbFrac (w : World) (u : E3) (n : S2) : ℝ :=
  (w.cmbTemp n - w.T0 * @inner ℝ _ _ u (n : E3) / w.c) / w.T0 - 1

/-- Fractional source-count anisotropy in direction `n` seen by the same boosted observer. -/
def countFrac (w : World) (u : E3) (n : S2) : ℝ :=
  (w.counts n - w.nbar * ebK w * @inner ℝ _ _ u (n : E3) / w.c) / w.nbar - 1

/-- A uniform anisotropy floor: one ε > 0 such that every observer, at every velocity,
sees an anisotropy of at least ε in the CMB or in the source counts in some direction. -/
def Result (w : World) : Prop :=
  ∃ ε > 0, ∀ u : E3, ∃ n : S2, ε ≤ |cmbFrac w u n| ∨ ε ≤ |countFrac w u n|

-- @@ Proof
lemma cmbFrac_eq (w : World) (u : E3) (n : S2) :
    cmbFrac w u n = @inner ℝ _ _ (w.vCMB - u) (n : E3) * w.c⁻¹ := by
  have hT := w.hT0.ne'
  have hc := w.hc.ne'
  unfold cmbFrac
  rw [w.cmb_kinematic n, inner_sub_left]
  field_simp
  try ring

lemma countFrac_eq (w : World) (u : E3) (n : S2) :
    countFrac w u n = ebK w * @inner ℝ _ _ (w.vMat - u) (n : E3) * w.c⁻¹ := by
  have hN := w.hnbar.ne'
  have hc := w.hc.ne'
  unfold countFrac ebK
  rw [w.counts_ellisBaldwin n, inner_sub_left]
  field_simp
  try ring

lemma exists_aligned (a : E3) : ∃ n : S2, @inner ℝ _ _ a (n : E3) = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha
    have he : ‖(EuclideanSpace.basisFun (Fin 3) ℝ) 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    refine ⟨⟨(EuclideanSpace.basisFun (Fin 3) ℝ) 0, by simpa using he⟩, ?_⟩
    simp
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hn' := hn.ne'
    have hu : ‖(‖a‖⁻¹ • a)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn']
    refine ⟨⟨‖a‖⁻¹ • a, by simpa using hu⟩, ?_⟩
    show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    try ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hK : 0 < ebK w := by
    have h1 : 0 < w.x * (1 + w.alpha) := mul_pos w.hx (by linarith [w.halpha])
    unfold ebK
    linarith
  have hK1 : 0 < ebK w + 1 := by linarith
  have hc := w.hc
  have hci : 0 ≤ w.c⁻¹ := inv_nonneg.mpr hc.le
  have hd : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  refine ⟨ebK w * ‖w.vMat - w.vCMB‖ / (ebK w + 1) * w.c⁻¹, ?_, ?_⟩
  · exact mul_pos (div_pos (mul_pos hK hd) hK1) (inv_pos.mpr hc)
  · intro u
    have htri : ‖w.vMat - w.vCMB‖ ≤ ‖w.vMat - u‖ + ‖w.vCMB - u‖ := by
      calc ‖w.vMat - w.vCMB‖ = ‖(w.vMat - u) - (w.vCMB - u)‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ ‖w.vMat - u‖ + ‖w.vCMB - u‖ := norm_sub_le _ _
    by_cases h1 : ebK w * ‖w.vMat - w.vCMB‖ / (ebK w + 1) ≤ ‖w.vCMB - u‖
    · obtain ⟨n, hn⟩ := exists_aligned (w.vCMB - u)
      refine ⟨n, Or.inl ?_⟩
      rw [cmbFrac_eq, hn]
      exact le_trans (mul_le_mul_of_nonneg_right h1 hci) (le_abs_self _)
    · push_neg at h1
      obtain ⟨n, hn⟩ := exists_aligned (w.vMat - u)
      refine ⟨n, Or.inr ?_⟩
      rw [countFrac_eq, hn]
      have h2 : ebK w * ‖w.vMat - w.vCMB‖ / (ebK w + 1) ≤ ebK w * ‖w.vMat - u‖ := by
        rw [div_le_iff₀ hK1]
        rw [lt_div_iff₀ hK1] at h1
        nlinarith [mul_le_mul_of_nonneg_left htri (le_of_lt (mul_pos hK hK1)),
          mul_lt_mul_of_pos_left h1 hK]
      exact le_trans (mul_le_mul_of_nonneg_right h2 hci) (le_abs_self _)

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : E3)‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨n, hn⟩ := h 0
  rw [cmbFrac_eq, countFrac_eq] at hn
  have h0 : (mkWorld 0 0 hC hC).vCMB = 0 := rfl
  have h0' : (mkWorld 0 0 hC hC).vMat = 0 := rfl
  rw [h0, h0', sub_zero, inner_zero_left] at hn
  simp only [zero_mul, mul_zero, abs_zero] at hn
  rcases hn with hn | hn <;> linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨ε, hε, h⟩ heq
  obtain ⟨n, hn⟩ := h w.vCMB
  rw [cmbFrac_eq, countFrac_eq, heq, sub_self, inner_zero_left] at hn
  simp only [zero_mul, mul_zero, abs_zero] at hn
  rcases hn with hn | hn <;> linarith
