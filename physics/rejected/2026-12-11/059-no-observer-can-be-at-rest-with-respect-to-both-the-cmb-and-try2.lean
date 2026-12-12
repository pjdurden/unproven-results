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
/-- Ellis–Baldwin kinematic coefficient 2 + x(1+α). -/
def kEB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer boosted by `u` relative to ours (first order in v/c). -/
def cmbSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n - w.T0 * (@inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer boosted by `u` relative to ours (first order in v/c). -/
def countsSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n - w.nbar * kEB w * (@inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Velocity-equivalent CMB anisotropy in direction `n` for the boosted observer. -/
def cmbBeta (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  cmbSeen w u n / w.T0 - 1

/-- Velocity-equivalent count anisotropy in direction `n` for the boosted observer. -/
def countBeta (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (countsSeen w u n / w.nbar - 1) / kEB w

/-- There is a fixed sky direction and a positive floor such that every observer, whatever
their velocity, sees combined CMB plus count anisotropy along it of at least that floor. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∃ ε : ℝ, 0 < ε ∧
    ∀ u : EuclideanSpace ℝ (Fin 3), ε ≤ |cmbBeta w u n| + |countBeta w u n|

-- @@ Proof
lemma kEB_pos (w : World) : 0 < kEB w := by
  unfold kEB
  have h1 : (0:ℝ) < 1 + w.alpha := by linarith [w.halpha]
  have := mul_pos w.hx h1
  linarith

lemma cmbBeta_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    cmbBeta w u n =
      (@inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))
        - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3))) / w.c := by
  unfold cmbBeta cmbSeen
  rw [w.cmb_kinematic n]
  have h1 := w.hT0.ne'
  have h2 := w.hc.ne'
  field_simp
  try ring

lemma countBeta_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    countBeta w u n =
      (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3))) / w.c := by
  have hK := (kEB_pos w).ne'
  unfold countBeta countsSeen
  rw [w.counts_ellisBaldwin n]
  unfold kEB at hK ⊢
  have h1 := w.hnbar.ne'
  have h2 := w.hc.ne'
  field_simp
  try ring

/-- Unit vector along a nonzero vector, as a point of the celestial sphere. -/
def unitOf (d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0) : S2 :=
  ⟨‖d‖⁻¹ • d, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]⟩

lemma inner_unit (d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0) :
    @inner ℝ _ _ d ((unitOf d hd : S2) : EuclideanSpace ℝ (Fin 3)) = ‖d‖ := by
  show @inner ℝ _ _ d (‖d‖⁻¹ • d) = ‖d‖
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul]

lemma abs_sum_ge (A B U c D : ℝ) (h : A - B = D) :
    D / c ≤ |(B - U) / c| + |(A - U) / c| := by
  have e : (A - U) / c - (B - U) / c = D / c := by rw [← h]; ring
  linarith [le_abs_self ((A - U) / c), neg_abs_le ((B - U) / c)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hne : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have hpos : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hne
  refine ⟨unitOf _ hne, ‖w.vMat - w.vCMB‖ / w.c, div_pos hpos w.hc, fun u => ?_⟩
  rw [cmbBeta_eq, countBeta_eq]
  have key := inner_unit _ hne
  rw [inner_sub_left] at key
  exact abs_sum_ge _ _ _ _ _ key

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld 0 0 (by simp) (by simp), ?_⟩
  rintro ⟨n, ε, hε, hall⟩
  have h := hall 0
  rw [cmbBeta_eq, countBeta_eq] at h
  simp [mkWorld] at h
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hr heq
  obtain ⟨n, ε, hε, hall⟩ := hr
  have h1 := hall w.vCMB
  rw [cmbBeta_eq, countBeta_eq, heq] at h1
  simp at h1
  linarith
