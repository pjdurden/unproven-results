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
def ebFactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature map seen by an observer moving with velocity `u` relative to us
(first order in v/c). -/
def boostTemp (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source-count map seen by an observer moving with velocity `u` relative to us. -/
def boostCounts (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Some subluminal observer finds one direction that is at once its strictly hottest CMB
direction and its strictly emptiest source-count direction: the two dipoles are antiparallel. -/
def Result (w : World) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ < w.c ∧ ‖w.vCMB + u‖ < w.c ∧ ‖w.vMat + u‖ < w.c ∧
    ∃ n : S2, (∀ m : S2, boostTemp w u m ≤ boostTemp w u n) ∧
      (∀ m : S2, boostCounts w u n ≤ boostCounts w u m) ∧
      (∃ m : S2, boostTemp w u m < boostTemp w u n) ∧
      (∃ m : S2, boostCounts w u n < boostCounts w u m)

-- @@ Proof
lemma ebFactor_pos (w : World) : 0 < ebFactor w := by
  unfold ebFactor
  have h1 : 0 < 1 + w.alpha := by linarith [w.halpha]
  have h2 := mul_pos w.hx h1
  linarith

lemma sphere_min (a : EuclideanSpace ℝ (Fin 3)) (ha : a ≠ 0) :
    ∃ n : S2, (∀ m : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))
        ≤ @inner ℝ _ _ a (m : EuclideanSpace ℝ (Fin 3))) ∧
      ∃ m : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))
        < @inner ℝ _ _ a (m : EuclideanSpace ℝ (Fin 3)) := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hinv : ‖a‖⁻¹ * ‖a‖ = 1 := inv_mul_cancel₀ hpos.ne'
  have hn : (-(‖a‖⁻¹) • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, norm_inv, norm_norm, hinv]
  have hn' : (‖a‖⁻¹ • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hinv]
  have hin : @inner ℝ _ _ a (-(‖a‖⁻¹) • a) = -‖a‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination (-‖a‖) * hinv
  have hin' : @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination ‖a‖ * hinv
  refine ⟨⟨_, hn⟩, fun m => ?_, ⟨⟨_, hn'⟩, ?_⟩⟩
  · show @inner ℝ _ _ a (-(‖a‖⁻¹) • a) ≤ @inner ℝ _ _ a (m : EuclideanSpace ℝ (Fin 3))
    rw [hin]
    have h1 := abs_real_inner_le_norm a (m : EuclideanSpace ℝ (Fin 3))
    have hm : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    rw [hm, mul_one] at h1
    linarith [neg_abs_le (@inner ℝ _ _ a (m : EuclideanSpace ℝ (Fin 3)))]
  · show @inner ℝ _ _ a (-(‖a‖⁻¹) • a) < @inner ℝ _ _ a (‖a‖⁻¹ • a)
    rw [hin, hin']
    linarith

lemma le_aux (T c p q : ℝ) (hT : 0 < T) (hc : 0 < c) (h : q ≤ p) :
    T * (1 + -p / c) ≤ T * (1 + -q / c) := by
  have h1 : 0 ≤ (p - q) * (T / c) := mul_nonneg (by linarith) (div_nonneg hT.le hc.le)
  have e : T * (1 + -q / c) - T * (1 + -p / c) = (p - q) * (T / c) := by ring
  linarith

lemma lt_aux (T c p q : ℝ) (hT : 0 < T) (hc : 0 < c) (h : q < p) :
    T * (1 + -p / c) < T * (1 + -q / c) := by
  have h1 : 0 < (p - q) * (T / c) := mul_pos (by linarith) (div_pos hT hc)
  have e : T * (1 + -q / c) - T * (1 + -p / c) = (p - q) * (T / c) := by ring
  linarith

lemma cnt_le_aux (N c e p q : ℝ) (hN : 0 < N) (hc : 0 < c) (he : 0 < e) (h : q ≤ p) :
    N * (1 + e * q / c) ≤ N * (1 + e * p / c) := by
  have h1 : 0 ≤ (p - q) * (N * e / c) :=
    mul_nonneg (by linarith) (div_nonneg (mul_pos hN he).le hc.le)
  have e1 : N * (1 + e * p / c) - N * (1 + e * q / c) = (p - q) * (N * e / c) := by ring
  linarith

lemma cnt_lt_aux (N c e p q : ℝ) (hN : 0 < N) (hc : 0 < c) (he : 0 < e) (h : q < p) :
    N * (1 + e * q / c) < N * (1 + e * p / c) := by
  have h1 : 0 < (p - q) * (N * e / c) :=
    mul_pos (by linarith) (div_pos (mul_pos hN he) hc)
  have e1 : N * (1 + e * p / c) - N * (1 + e * q / c) = (p - q) * (N * e / c) := by ring
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hc := w.hc
  have heb := ebFactor_pos w
  have hd : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr h
  have ha : (1 / 2 : ℝ) • (w.vMat - w.vCMB) ≠ 0 := smul_ne_zero (by norm_num) hd
  obtain ⟨n, hle, m0, hlt⟩ := sphere_min _ ha
  have hC : w.vCMB + -((1 / 2 : ℝ) • (w.vCMB + w.vMat))
      = -((1 / 2 : ℝ) • (w.vMat - w.vCMB)) := by module
  have hM : w.vMat + -((1 / 2 : ℝ) • (w.vCMB + w.vMat))
      = (1 / 2 : ℝ) • (w.vMat - w.vCMB) := by module
  have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsub := norm_sub_le w.vMat w.vCMB
  have hadd := norm_add_le w.vCMB w.vMat
  have h1 := w.hvCMB
  have h2 := w.hvMat
  refine ⟨-((1 / 2 : ℝ) • (w.vCMB + w.vMat)), ?_, ?_, ?_, n, ?_, ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, hhalf]
    linarith
  · rw [hC, norm_neg, norm_smul, hhalf]
    linarith
  · rw [hM, norm_smul, hhalf]
    linarith
  · intro m
    unfold boostTemp
    rw [hC, inner_neg_left, inner_neg_left]
    exact le_aux _ _ _ _ w.hT0 hc (hle m)
  · intro m
    unfold boostCounts
    rw [hM]
    exact cnt_le_aux _ _ _ _ _ w.hnbar hc heb (hle m)
  · refine ⟨m0, ?_⟩
    unfold boostTemp
    rw [hC, inner_neg_left, inner_neg_left]
    exact lt_aux _ _ _ _ w.hT0 hc hlt
  · refine ⟨m0, ?_⟩
    unfold boostCounts
    rw [hM]
    exact cnt_lt_aux _ _ _ _ _ w.hnbar hc heb hlt

lemma rev_aux (T N c e p q : ℝ) (hT : 0 < T) (hN : 0 < N) (hc : 0 < c) (he : 0 < e)
    (h1 : T * (1 + p / c) < T * (1 + q / c))
    (h2 : N * (1 + e * q / c) ≤ N * (1 + e * p / c)) : False := by
  rw [mul_div_assoc, mul_div_assoc] at h2
  have hlt : p / c < q / c := by
    by_contra hcon
    push_neg at hcon
    have : T * (1 + q / c) ≤ T * (1 + p / c) :=
      mul_le_mul_of_nonneg_left (by linarith) hT.le
    linarith
  have h3 : e * (p / c) < e * (q / c) := mul_lt_mul_of_pos_left hlt he
  have h4 : N * (1 + e * (p / c)) < N * (1 + e * (q / c)) :=
    mul_lt_mul_of_pos_left (by linarith) hN
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hr heq
  obtain ⟨u, _, _, _, n, _, h2, ⟨m, hm⟩, _⟩ := hr
  have h2' := h2 m
  unfold boostTemp at hm
  unfold boostCounts at h2'
  rw [heq] at h2'
  exact rev_aux _ _ _ _ _ _ w.hT0 w.hnbar w.hc (ebFactor_pos w) hm h2'

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun hr => hw (reverse w hr)⟩
