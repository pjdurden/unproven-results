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
/-- Observed counts minus the counts predicted from the CMB temperature map if matter
shared the CMB rest frame. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Sum of squared residuals over the three pointings of an orthonormal triad. -/
def triadPower (w : World)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∑ i, (residual w ⟨b i, mem_sphere_zero_iff_norm.2 (b.orthonormal.1 i)⟩) ^ 2

/-- Every orthonormal triad of pointings measures one and the same strictly positive
residual power. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧
    ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), triadPower w b = P

-- @@ Proof
lemma residual_eq (w : World) (n : S2) :
    residual w n = w.nbar * (2 + w.x * (1 + w.alpha)) *
      @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have hT : w.T0 ≠ 0 := w.hT0.ne'
  have hc : w.c ≠ 0 := w.hc.ne'
  unfold residual
  rw [w.counts_ellisBaldwin n, w.cmb_kinematic n, inner_sub_left]
  have key : w.T0 * (1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c) / w.T0
      = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    first
      | field_simp
      | (field_simp; ring)
  rw [key]
  ring

lemma residual_mk (w : World) (u : EuclideanSpace ℝ (Fin 3))
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    residual w ⟨u, hu⟩ = w.nbar * (2 + w.x * (1 + w.alpha)) *
      @inner ℝ _ _ (w.vMat - w.vCMB) u / w.c :=
  residual_eq w ⟨u, hu⟩

lemma parseval (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (d : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, (@inner ℝ _ _ d (b i)) ^ 2 = ‖d‖ ^ 2 := by
  have h := b.sum_inner_mul_inner d d
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  first
    | (rw [sq, real_inner_comm (b i) d])
    | (rw [sq, real_inner_comm d (b i)])

lemma triadPower_eq (w : World)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    triadPower w b = (w.nbar * (2 + w.x * (1 + w.alpha)) / w.c) ^ 2 *
      ‖w.vMat - w.vCMB‖ ^ 2 := by
  unfold triadPower
  rw [← parseval b (w.vMat - w.vCMB), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [residual_mk]
  ring

lemma amp_pos (w : World) : 0 < 2 + w.x * (1 + w.alpha) := by
  have h1 : (0 : ℝ) < 1 + w.alpha := by linarith [w.halpha]
  have h2 := mul_pos w.hx h1
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hd : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.2 h
  refine ⟨(w.nbar * (2 + w.x * (1 + w.alpha)) / w.c) ^ 2 * ‖w.vMat - w.vCMB‖ ^ 2,
    ?_, fun b => triadPower_eq w b⟩
  apply mul_pos
  · apply pow_pos
    exact div_pos (mul_pos w.hnbar (amp_pos w)) w.hc
  · apply pow_pos
    exact norm_pos_iff.2 hd

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨P, hP, h⟩
  have h1 := h (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [triadPower_eq] at h1
  have hd : (mkWorld 0 0 hC hC).vMat - (mkWorld 0 0 hC hC).vCMB = 0 := by
    show (0 : EuclideanSpace ℝ (Fin 3)) - 0 = 0
    exact sub_self 0
  rw [hd, norm_zero] at h1
  have hP0 : P = 0 := by
    rw [← h1]
    ring
  linarith
