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
/-- Source counts in direction `n` predicted from the CMB temperature map, assuming the
count dipole is the Ellis–Baldwin kinematic dipole of the CMB-inferred velocity. -/
def countsFromCMB (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Every nonempty open patch of sky (any survey footprint) contains a direction where the
observed counts differ from the CMB-predicted counts. -/
def Result (w : World) : Prop :=
  ∀ U : Set S2, IsOpen U → U.Nonempty → ∃ n ∈ U, w.counts n ≠ countsFromCMB w n

-- @@ Proof
theorem exists_inner_ne_on_open {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n ∈ U, @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  obtain ⟨n0, hn0⟩ := hne
  by_cases h0 : @inner ℝ _ _ u (n0 : EuclideanSpace ℝ (Fin 3)) = 0
  · have hn0norm : ‖(n0 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp n0.2
    have hv : ∀ t : ℝ, (n0 : EuclideanSpace ℝ (Fin 3)) + t • u ≠ 0 := by
      intro t hvt
      have h1 : @inner ℝ _ _ (n0 : EuclideanSpace ℝ (Fin 3))
          ((n0 : EuclideanSpace ℝ (Fin 3)) + t • u) = 1 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn0norm,
          real_inner_comm u (n0 : EuclideanSpace ℝ (Fin 3)), h0] <;> norm_num
      rw [hvt, inner_zero_right] at h1
      norm_num at h1
    have hmem : ∀ t : ℝ, ‖(n0 : EuclideanSpace ℝ (Fin 3)) + t • u‖⁻¹ •
        ((n0 : EuclideanSpace ℝ (Fin 3)) + t • u) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      intro t
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv t))]
    have hc1 : Continuous (fun t : ℝ => (n0 : EuclideanSpace ℝ (Fin 3)) + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hf : Continuous (fun t : ℝ => ‖(n0 : EuclideanSpace ℝ (Fin 3)) + t • u‖⁻¹ •
        ((n0 : EuclideanSpace ℝ (Fin 3)) + t • u)) :=
      (hc1.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hv t))).smul hc1
    have hγ : Continuous (fun t : ℝ => (⟨_, hmem t⟩ : S2)) := hf.subtype_mk hmem
    have heq : (⟨_, hmem 0⟩ : S2) = n0 := Subtype.ext (by simp [hn0norm])
    have h0mem : (0 : ℝ) ∈ (fun t : ℝ => (⟨_, hmem t⟩ : S2)) ⁻¹' U := by
      show (⟨_, hmem 0⟩ : S2) ∈ U
      rw [heq]; exact hn0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0mem
    have hmemb : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    refine ⟨⟨_, hmem (ε / 2)⟩, hball hmemb, ?_⟩
    show @inner ℝ _ _ u (‖(n0 : EuclideanSpace ℝ (Fin 3)) + (ε / 2) • u‖⁻¹ •
        ((n0 : EuclideanSpace ℝ (Fin 3)) + (ε / 2) • u)) ≠ 0
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, h0,
      real_inner_self_eq_norm_sq, zero_add]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv _)))
      (mul_pos (half_pos hε) (pow_pos (norm_pos_iff.mpr hu) 2)).ne'
  · exact ⟨n0, hn0, h0⟩

theorem cmb_frac (w : World) (n : S2) :
    w.cmbTemp n / w.T0 = 1 + @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  rw [w.cmb_kinematic n, div_eq_iff (ne_of_gt w.hT0)]; ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro U hU hne
  have hw' : w.vMat ≠ w.vCMB := hw
  obtain ⟨n, hnU, hn⟩ := exists_inner_ne_on_open (sub_ne_zero.mpr hw') hU hne
  refine ⟨n, hnU, fun h => hn ?_⟩
  have hA : 0 < 2 + w.x * (1 + w.alpha) := by
    have h1 : 0 < w.x * (1 + w.alpha) := mul_pos w.hx (by linarith [w.halpha])
    linarith
  have h1 := h
  rw [countsFromCMB, cmb_frac w n, w.counts_ellisBaldwin n] at h1
  have h2 := mul_left_cancel₀ (ne_of_gt w.hnbar) h1
  rw [inner_sub_left]
  have h3 : (2 + w.x * (1 + w.alpha)) *
      (@inner ℝ _ _ w.vMat (n : EuclideanSpace ℝ (Fin 3))
        - @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3))) / w.c = 0 := by
    linear_combination h2
  rcases div_eq_zero_iff.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (ne_of_gt hA)
    · exact h5
  · exact absurd h4 (ne_of_gt w.hc)

theorem univ_nonempty_S2 : (Set.univ : Set S2).Nonempty :=
  ⟨⟨(EuclideanSpace.basisFun (Fin 3) ℝ) 0, by
    rw [mem_sphere_zero_iff_norm]; exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0⟩,
    trivial⟩

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, fun h => ?_⟩
  unfold Result at h
  obtain ⟨n, -, hn⟩ := h Set.univ isOpen_univ univ_nonempty_S2
  apply hn
  norm_num [countsFromCMB, mkWorld]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w h
  unfold Result at h
  unfold Hypothesis
  intro hw
  obtain ⟨n, -, hn⟩ := h Set.univ isOpen_univ univ_nonempty_S2
  apply hn
  rw [countsFromCMB, cmb_frac w n, w.counts_ellisBaldwin n, hw]
  ring
