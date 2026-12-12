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

/-- Ellis–Baldwin consistency residual along `n` for the boosted observer:
fractional count fluctuation minus `D` times fractional temperature fluctuation. -/
def ebResidual (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (boostedCounts w δ n / w.nbar - 1) - ebAmp w * (boostedTemp w δ n / w.T0 - 1)

/-- For every observer velocity and every triad of mutually perpendicular sky directions,
the Ellis–Baldwin residual is nonzero along at least one direction of the triad. -/
def Result (w : World) : Prop :=
  ∀ δ : EuclideanSpace ℝ (Fin 3), ∀ n : Fin 3 → S2,
    (∀ i j, i ≠ j →
      @inner ℝ _ _ (n i : EuclideanSpace ℝ (Fin 3)) (n j : EuclideanSpace ℝ (Fin 3)) = 0) →
    ∃ i, ebResidual w δ (n i) ≠ 0

-- @@ Proof
lemma ebAmp_pos (w : World) : 0 < ebAmp w := by
  have h := mul_pos w.hx (by linarith [w.halpha] : (0:ℝ) < 1 + w.alpha)
  unfold ebAmp
  linarith

lemma residual_eq (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    ebResidual w δ n
      = ebAmp w * @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold ebResidual boostedCounts boostedTemp
  rw [w.counts_ellisBaldwin, w.cmb_kinematic, inner_sub_left]
  have hc := w.hc.ne'
  have hT := w.hT0.ne'
  have hN := w.hnbar.ne'
  unfold ebAmp
  field_simp
  ring

lemma eq_zero_of_orth_triad (u : EuclideanSpace ℝ (Fin 3)) (n : Fin 3 → S2)
    (hn : ∀ i j, i ≠ j →
      @inner ℝ _ _ (n i : EuclideanSpace ℝ (Fin 3)) (n j : EuclideanSpace ℝ (Fin 3)) = 0)
    (hu : ∀ i, @inner ℝ _ _ u (n i : EuclideanSpace ℝ (Fin 3)) = 0) : u = 0 := by
  have hon : Orthonormal ℝ (fun i => (n i : EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨fun i => ?_, fun i j hij => hn i j hij⟩
    exact mem_sphere_zero_iff_norm.mp (n i).2
  have hli := hon.linearIndependent
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ∀ i, b i = (n i : EuclideanSpace ℝ (Fin 3)) := fun i => by
    simp [b]
  have hsum : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
  have h0 : @inner ℝ _ _ u u = 0 := by
    calc @inner ℝ _ _ u u = @inner ℝ _ _ u (∑ i, b.repr u i • b i) := by rw [← hsum]
      _ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [inner_smul_right, hb, hu i, mul_zero]
  exact inner_self_eq_zero.mp h0

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h δ n hn
  by_contra hcon
  push_neg at hcon
  have hD := ebAmp_pos w
  have hu : ∀ i, @inner ℝ _ _ (w.vMat - w.vCMB) (n i : EuclideanSpace ℝ (Fin 3)) = 0 := by
    intro i
    have hi : ebAmp w * @inner ℝ _ _ (w.vMat - w.vCMB) (n i : EuclideanSpace ℝ (Fin 3))
        / w.c = 0 := by
      rw [← residual_eq]; exact hcon i
    rw [div_eq_zero_iff] at hi
    rcases hi with hi | hi
    · rcases mul_eq_zero.mp hi with h1 | h1
      · exact absurd h1 (ne_of_gt hD)
      · exact h1
    · exact absurd hi (ne_of_gt w.hc)
  have h0 := eq_zero_of_orth_triad _ n hn hu
  exact h (sub_eq_zero.mp h0)

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, fun h => ?_⟩
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let n : Fin 3 → S2 := fun i => ⟨B i, mem_sphere_zero_iff_norm.mpr (B.orthonormal.1 i)⟩
  obtain ⟨i, hi⟩ := h 0 n (fun i j hij => B.orthonormal.2 hij)
  apply hi
  rw [residual_eq]
  simp [mkWorld]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR heq
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let n : Fin 3 → S2 := fun i => ⟨B i, mem_sphere_zero_iff_norm.mpr (B.orthonormal.1 i)⟩
  obtain ⟨i, hi⟩ := hR 0 n (fun i j hij => B.orthonormal.2 hij)
  apply hi
  rw [residual_eq, heq, sub_self, inner_zero_left, mul_zero, zero_div]
