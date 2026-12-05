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

/-- CMB-calibrated count residual, built only from observed maps, means, slope and index:
fractional count excess minus the Ellis–Baldwin factor times the fractional CMB excess. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - Kfactor w * (w.cmbTemp n / w.T0 - 1)

/-- The residual sky map has exactly one direction of maximum: a unique preferred direction. -/
def Result (w : World) : Prop :=
  ∃! n : S2, ∀ m : S2, residual w m ≤ residual w n

-- @@ Proof
lemma residual_eq (w : World) (n : S2) :
    residual w n = Kfactor w / w.c * @inner ℝ _ _ (w.vMat - w.vCMB) (n : E3) := by
  have hc1 : w.counts n / w.nbar
      = 1 + Kfactor w * @inner ℝ _ _ w.vMat (n : E3) / w.c := by
    rw [div_eq_iff w.hnbar.ne', w.counts_ellisBaldwin n]
    unfold Kfactor
    ring
  have hc2 : w.cmbTemp n / w.T0 = 1 + @inner ℝ _ _ w.vCMB (n : E3) / w.c := by
    rw [div_eq_iff w.hT0.ne', w.cmb_kinematic n]
    ring
  unfold residual
  rw [hc1, hc2, inner_sub_left]
  ring

lemma Kfactor_pos (w : World) : 0 < Kfactor w := by
  unfold Kfactor
  have h := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
  linarith

lemma unique_max (d : E3) (hd : d ≠ 0) (k : ℝ) (hk : 0 < k) :
    ∃! n : S2, ∀ m : S2,
      k * @inner ℝ _ _ d (m : E3) ≤ k * @inner ℝ _ _ d (n : E3) := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hn0 : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  have key : ∀ m : S2, @inner ℝ _ _ d (m : E3) ≤ ‖d‖ := by
    intro m
    have h := real_inner_le_norm d (m : E3)
    rw [norm_eq_of_mem_sphere m, mul_one] at h
    exact h
  have hval : @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hdn.ne', one_mul]
  refine ⟨⟨‖d‖⁻¹ • d, hn0⟩, ?_, ?_⟩
  · intro m
    show k * @inner ℝ _ _ d (m : E3) ≤ k * @inner ℝ _ _ d (‖d‖⁻¹ • d)
    rw [hval]
    exact mul_le_mul_of_nonneg_left (key m) hk.le
  · intro n hn
    have h1 := hn ⟨‖d‖⁻¹ • d, hn0⟩
    change k * @inner ℝ _ _ d (‖d‖⁻¹ • d) ≤ k * @inner ℝ _ _ d (n : E3) at h1
    rw [hval] at h1
    have h2 : ‖d‖ ≤ @inner ℝ _ _ d (n : E3) := by
      by_contra hcon
      have hlt := not_le.mp hcon
      have := mul_lt_mul_of_pos_left hlt hk
      linarith
    have h3 : @inner ℝ _ _ d (n : E3) = ‖d‖ * ‖(n : E3)‖ := by
      rw [norm_eq_of_mem_sphere n, mul_one]
      exact le_antisymm (key n) h2
    rw [inner_eq_norm_mul_iff_real, norm_eq_of_mem_sphere n, one_smul] at h3
    apply Subtype.ext
    show (n : E3) = ‖d‖⁻¹ • d
    calc (n : E3) = ‖d‖⁻¹ • (‖d‖ • (n : E3)) := by
          rw [smul_smul, inv_mul_cancel₀ hdn.ne', one_smul]
      _ = ‖d‖⁻¹ • d := by rw [← h3]

lemma two_points_aux (e : E3) (he : ‖e‖ = 1) : ∃ p q : S2, p ≠ q := by
  refine ⟨⟨e, mem_sphere_zero_iff_norm.mpr he⟩,
    ⟨-e, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he])⟩, ?_⟩
  intro h
  have h' : e = -e := congrArg Subtype.val h
  have h3 : e + e = 0 := by
    calc e + e = e + -e := by rw [← h']
      _ = 0 := add_neg_cancel e
  have h4 : (2 : ℝ) • e = 0 := by rw [two_smul]; exact h3
  rcases smul_eq_zero.mp h4 with h5 | h5
  · norm_num at h5
  · rw [h5, norm_zero] at he
    norm_num at he

lemma two_points : ∃ p q : S2, p ≠ q := by
  have he : ‖(EuclideanSpace.basisFun (Fin 3) ℝ) 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  exact two_points_aux _ he

lemma not_unique_of_zero (f : S2 → ℝ) (hf : ∀ m, f m = 0) :
    ¬ ∃! n : S2, ∀ m, f m ≤ f n := by
  rintro ⟨n, -, hu⟩
  obtain ⟨p, q, hpq⟩ := two_points
  exact hpq ((hu p (fun m => by simp [hf])).trans (hu q (fun m => by simp [hf])).symm)

lemma not_result_of_eq (w : World) (h : w.vMat = w.vCMB) : ¬ Result w := by
  intro hr
  exact not_unique_of_zero (residual w)
    (fun m => by rw [residual_eq, h, sub_self, inner_zero_left, mul_zero]) hr

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hk : 0 < Kfactor w / w.c := div_pos (Kfactor_pos w) w.hc
  have hf : residual w =
      fun m : S2 => Kfactor w / w.c * @inner ℝ _ _ (w.vMat - w.vCMB) (m : E3) :=
    funext (residual_eq w)
  show ∃! n : S2, ∀ m : S2, residual w m ≤ residual w n
  rw [hf]
  exact unique_max _ (sub_ne_zero.mpr hw) _ hk

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  exact ⟨mkWorld 0 0 hC hC, not_result_of_eq _ rfl⟩

theorem reverse : ∀ w : World, Result w → Hypothesis w :=
  fun w hr h => not_result_of_eq w h hr
