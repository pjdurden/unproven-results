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
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer with an extra velocity `δ` (first order Doppler). -/
def boostedTemp (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Source counts seen by an observer with an extra velocity `δ` (first order Ellis–Baldwin). -/
def boostedCounts (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n + w.nbar * ebAmp w * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Combined anisotropy along `n` for the boosted observer: fractional temperature fluctuation
plus fractional count fluctuation normalised by the Ellis–Baldwin factor. -/
def anis (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  |boostedTemp w δ n / w.T0 - 1| + |boostedCounts w δ n / w.nbar - 1| / ebAmp w

/-- There is a fixed sky direction along which every observer, whatever its velocity,
sees a combined CMB plus source count anisotropy bounded away from zero. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : EuclideanSpace ℝ (Fin 3), ε ≤ anis w δ n

-- @@ Proof
lemma ebAmp_pos (w : World) : 0 < ebAmp w := by
  unfold ebAmp
  have h1 : 0 < 1 + w.alpha := by linarith [w.halpha]
  have := mul_pos w.hx h1
  linarith

lemma temp_fluct (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    boostedTemp w δ n / w.T0 - 1 =
      (@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c := by
  have hT := w.hT0.ne'
  unfold boostedTemp
  rw [w.cmb_kinematic n]
  have e : w.T0 * (1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c)
      + w.T0 * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c
      = w.T0 * (1 + (@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c) := by ring
  rw [e, mul_div_cancel_left₀ _ hT]
  ring

lemma counts_fluct (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    boostedCounts w δ n / w.nbar - 1 =
      ebAmp w * (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c := by
  have hN := w.hnbar.ne'
  unfold boostedCounts
  rw [w.counts_ellisBaldwin n]
  have e : w.nbar * (1 + (2 + w.x * (1 + w.alpha))
        * @inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3)) / w.c)
      + w.nbar * ebAmp w * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c
      = w.nbar * (1 + ebAmp w * (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c) := by
    simp only [ebAmp]; ring
  rw [e, mul_div_cancel_left₀ _ hN]
  ring

lemma anis_ge (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
      - @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))) / w.c ≤ anis w δ n := by
  have hD := ebAmp_pos w
  have hc := w.hc
  unfold anis
  rw [temp_fluct, counts_fluct]
  have e1 : |(@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c|
      = |@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))| / w.c := by
    rw [abs_div, abs_of_pos hc]
  have e2 : |ebAmp w * (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))) / w.c| / ebAmp w
      = |@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))| / w.c := by
    rw [abs_div, abs_mul, abs_of_pos hD, abs_of_pos hc, mul_div_assoc,
      mul_div_cancel_left₀ _ hD.ne']
  rw [e1, e2, ← add_div, div_le_div_iff_of_pos_right hc]
  linarith [le_abs_self (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3))),
    neg_abs_le (@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        + @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)))]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hu : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hnu : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hu
  have hn0 : ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)
      ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
  refine ⟨⟨_, hn0⟩, ‖w.vMat - w.vCMB‖ / w.c, div_pos hnu w.hc, fun δ => ?_⟩
  refine le_trans (le_of_eq ?_) (anis_ge w δ _)
  congr 1
  show ‖w.vMat - w.vCMB‖ =
    @inner ℝ _ _ w.vMat (‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB))
      - @inner ℝ _ _ w.vCMB (‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB))
  rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hnu.ne', one_mul]

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨n, ε, hε, hall⟩
  have h0 := hall 0
  have hv : (mkWorld 0 0 hC hC).vCMB = 0 := rfl
  have hm : (mkWorld 0 0 hC hC).vMat = 0 := rfl
  unfold anis at h0
  rw [temp_fluct, counts_fluct, hv, hm] at h0
  simp only [inner_zero_left, add_zero, zero_div, mul_zero, abs_zero] at h0
  linarith
