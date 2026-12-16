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
/-- CMB temperature in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c. -/
def tempSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Source counts in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c, with the Ellis-Baldwin amplitude. -/
def countSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n + w.nbar *
    ((2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- `p` is a point of the sky where the map `f` is largest. -/
def IsPeak (f : S2 → ℝ) (p : S2) : Prop := ∀ n : S2, f n ≤ f p

/-- For every observer slower than light, the great circle arc from the richest point `q` of
the source counts through the hottest point `p` of the CMB, continued, arrives at `e`. -/
def Radiant (w : World) (e : S2) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ < w.c →
    ∀ p q : S2, IsPeak (tempSeen w u) p → IsPeak (countSeen w u) q →
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        s • (p : EuclideanSpace ℝ (Fin 3))
          = t • (q : EuclideanSpace ℝ (Fin 3)) + (e : EuclideanSpace ℝ (Fin 3))

/-- There is exactly one point of the sky on which the arcs of all observers converge. -/
def Result (w : World) : Prop := ∃! e : S2, Radiant w e

-- @@ Proof
theorem s2_norm (p : S2) : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.2

theorem norm_normalized (a : EuclideanSpace ℝ (Fin 3)) (ha : a ≠ 0) :
    ‖(‖a‖⁻¹ • a)‖ = 1 := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

theorem tempSeen_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    tempSeen w u n = w.T0 + w.T0 / w.c *
      @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) := by
  unfold tempSeen
  rw [w.cmb_kinematic n, inner_add_left]
  ring

theorem countSeen_eq (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    countSeen w u n = w.nbar + w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) := by
  unfold countSeen
  rw [w.counts_ellisBaldwin n, inner_add_left]
  ring

theorem affine_peak (f : S2 → ℝ) (A B : ℝ) (hB : 0 < B) (a : EuclideanSpace ℝ (Fin 3))
    (hf : ∀ n : S2, f n = A + B * @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))) (p : S2) :
    IsPeak f p ↔ ∀ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))
      ≤ @inner ℝ _ _ a (p : EuclideanSpace ℝ (Fin 3)) := by
  constructor
  · intro h n
    have h1 : f n ≤ f p := h n
    rw [hf n, hf p] at h1
    refine not_lt.mp (fun hc => ?_)
    nlinarith [mul_pos hB (sub_pos.mpr hc)]
  · intro h n
    show f n ≤ f p
    rw [hf n, hf p]
    nlinarith [mul_nonneg hB.le (sub_nonneg.mpr (h n))]

theorem temp_peak (w : World) (u : EuclideanSpace ℝ (Fin 3)) (p : S2) :
    IsPeak (tempSeen w u) p ↔
      ∀ n : S2, @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3))
        ≤ @inner ℝ _ _ (w.vCMB + u) (p : EuclideanSpace ℝ (Fin 3)) :=
  affine_peak (tempSeen w u) w.T0 (w.T0 / w.c) (div_pos w.hT0 w.hc) (w.vCMB + u)
    (tempSeen_eq w u) p

theorem count_peak (w : World) (u : EuclideanSpace ℝ (Fin 3)) (p : S2) :
    IsPeak (countSeen w u) p ↔
      ∀ n : S2, @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3))
        ≤ @inner ℝ _ _ (w.vMat + u) (p : EuclideanSpace ℝ (Fin 3)) := by
  have hB : 0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c := by
    have h1 := w.hnbar
    have h2 := w.hx
    have h3 := w.halpha
    have h4 := w.hc
    positivity
  exact affine_peak (countSeen w u) w.nbar _ hB (w.vMat + u) (countSeen_eq w u) p

/-- The peak of a dipole points along the dipole vector. -/
theorem ray_of_peak (a : EuclideanSpace ℝ (Fin 3)) (p : S2)
    (h : ∀ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))
      ≤ @inner ℝ _ _ a (p : EuclideanSpace ℝ (Fin 3))) :
    a = ‖a‖ • (p : EuclideanSpace ℝ (Fin 3)) := by
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_smul]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hp := s2_norm p
    have h1 : @inner ℝ _ _ a (‖a‖⁻¹ • a)
        ≤ @inner ℝ _ _ a (p : EuclideanSpace ℝ (Fin 3)) :=
      h ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (norm_normalized a ha)⟩
    have h2 : @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    have h3 : ‖a‖ ≤ @inner ℝ _ _ a (p : EuclideanSpace ℝ (Fin 3)) :=
      le_trans (le_of_eq h2.symm) h1
    have h4 : ‖a - ‖a‖ • (p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_norm, hp]
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h3)]
    have h5 : ‖a - ‖a‖ • (p : EuclideanSpace ℝ (Fin 3))‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h4 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h5)

/-- A dipole vector along `p` has its peak at `p`. -/
theorem peak_of_ray (k : ℝ) (hk : 0 ≤ k) (p : S2) (n : S2) :
    @inner ℝ _ _ (k • (p : EuclideanSpace ℝ (Fin 3))) (n : EuclideanSpace ℝ (Fin 3))
      ≤ @inner ℝ _ _ (k • (p : EuclideanSpace ℝ (Fin 3)))
          (p : EuclideanSpace ℝ (Fin 3)) := by
  have h1 : @inner ℝ _ _ (p : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
      ≤ 1 := by
    have h := real_inner_le_norm (p : EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3))
    have hp := s2_norm p
    have hn := s2_norm n
    rw [hp, hn] at h
    linarith
  have h2 : @inner ℝ _ _ (p : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
      = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, s2_norm p, one_mul]
  have e1 := real_inner_smul_left (p : EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) k
  have e2 := real_inner_smul_left (p : EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) k
  rw [e1, e2, h2]
  nlinarith [mul_nonneg hk (sub_nonneg.mpr h1)]

theorem cone_core (a b d : EuclideanSpace ℝ (Fin 3)) (p q : S2) (r : ℝ)
    (h : a = b + d)
    (ha : a = ‖a‖ • (p : EuclideanSpace ℝ (Fin 3)))
    (hb : b = ‖b‖ • (q : EuclideanSpace ℝ (Fin 3))) :
    (r * ‖a‖) • (p : EuclideanSpace ℝ (Fin 3))
      = (r * ‖b‖) • (q : EuclideanSpace ℝ (Fin 3)) + r • d := by
  have e1 : (r * ‖a‖) • (p : EuclideanSpace ℝ (Fin 3)) = r • a :=
    (mul_smul r ‖a‖ (p : EuclideanSpace ℝ (Fin 3))).trans
      (congrArg (fun z => r • z) ha.symm)
  have e2 : (r * ‖b‖) • (q : EuclideanSpace ℝ (Fin 3)) = r • b :=
    (mul_smul r ‖b‖ (q : EuclideanSpace ℝ (Fin 3))).trans
      (congrArg (fun z => r • z) hb.symm)
  have e3 : r • a = r • (b + d) := congrArg (fun z => r • z) h
  rw [e1, e2, e3, smul_add]

/-- The observer at rest with respect to matter already pins down the convergence point. -/
theorem radiant_unique (w : World) (e e' : S2) (k : ℝ) (hk : 0 ≤ k)
    (hd : w.vCMB + -w.vMat = k • (e : EuclideanSpace ℝ (Fin 3)))
    (h : Radiant w e') : e' = e := by
  have hu : ‖-w.vMat‖ < w.c := by
    rw [norm_neg]
    exact w.hvMat
  have hq0 : ‖-(e : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm_neg]
    exact s2_norm e
  have hp : IsPeak (tempSeen w (-w.vMat)) e := by
    refine (temp_peak w (-w.vMat) e).mpr ?_
    rw [hd]
    exact peak_of_ray k hk e
  have hq : IsPeak (countSeen w (-w.vMat))
      ⟨-(e : EuclideanSpace ℝ (Fin 3)), mem_sphere_zero_iff_norm.mpr hq0⟩ := by
    refine (count_peak w (-w.vMat) _).mpr ?_
    intro n
    simp
  obtain ⟨s, t, hs, ht, hst⟩ := h _ hu _ _ hp hq
  have hst' : s • (e : EuclideanSpace ℝ (Fin 3))
      = t • (-(e : EuclideanSpace ℝ (Fin 3))) + (e' : EuclideanSpace ℝ (Fin 3)) := hst
  have h1 : (e' : EuclideanSpace ℝ (Fin 3))
      = (s + t) • (e : EuclideanSpace ℝ (Fin 3)) := by
    rw [add_smul, hst', smul_neg]
    abel
  have h2 : ‖(e' : EuclideanSpace ℝ (Fin 3))‖
      = ‖(s + t) • (e : EuclideanSpace ℝ (Fin 3))‖ := congrArg norm h1
  rw [s2_norm e', norm_smul, s2_norm e, mul_one,
    Real.norm_of_nonneg (add_nonneg hs ht)] at h2
  apply Subtype.ext
  rw [h1, ← h2, one_smul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.vMat ≠ w.vCMB := h
  have hd : w.vCMB - w.vMat ≠ 0 := sub_ne_zero.mpr h'.symm
  have hpos : 0 < ‖w.vCMB - w.vMat‖ := norm_pos_iff.mpr hd
  obtain ⟨e, hee⟩ : ∃ e : S2, (e : EuclideanSpace ℝ (Fin 3))
      = ‖w.vCMB - w.vMat‖⁻¹ • (w.vCMB - w.vMat) :=
    ⟨⟨‖w.vCMB - w.vMat‖⁻¹ • (w.vCMB - w.vMat),
      mem_sphere_zero_iff_norm.mpr (norm_normalized _ hd)⟩, rfl⟩
  show ∃! e : S2, Radiant w e
  refine ExistsUnique.intro e ?_ ?_
  · show Radiant w e
    intro u hu p q hp hq
    have ha := ray_of_peak (w.vCMB + u) p ((temp_peak w u p).mp hp)
    have hb := ray_of_peak (w.vMat + u) q ((count_peak w u q).mp hq)
    have hsum : w.vCMB + u = (w.vMat + u) + (w.vCMB - w.vMat) := by abel
    refine ⟨‖w.vCMB - w.vMat‖⁻¹ * ‖w.vCMB + u‖, ‖w.vCMB - w.vMat‖⁻¹ * ‖w.vMat + u‖,
      by positivity, by positivity, ?_⟩
    rw [hee]
    exact cone_core (w.vCMB + u) (w.vMat + u) (w.vCMB - w.vMat) p q _ hsum ha hb
  · intro e' he'
    refine radiant_unique w e e' ‖w.vCMB - w.vMat‖ (norm_nonneg _) ?_ he'
    rw [hee, smul_inv_smul₀ hpos.ne', sub_eq_add_neg]

/-- If the two frames coincide, slowly moving observers already rule out every candidate. -/
theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  show w.vMat ≠ w.vCMB
  intro h
  obtain ⟨e, he, _⟩ := hR
  have he' : Radiant w e := he
  have key : ∀ p : S2, ∃ k : ℝ, (e : EuclideanSpace ℝ (Fin 3))
      = k • (p : EuclideanSpace ℝ (Fin 3)) := by
    intro p
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r + ‖w.vCMB‖ < w.c :=
      ⟨(w.c - ‖w.vCMB‖) / 2, by linarith [w.hvCMB], by linarith [w.hvCMB]⟩
    have hu : ‖r • (p : EuclideanSpace ℝ (Fin 3)) - w.vCMB‖ < w.c := by
      have h1 := norm_sub_le (r • (p : EuclideanSpace ℝ (Fin 3))) w.vCMB
      have h2 : ‖r • (p : EuclideanSpace ℝ (Fin 3))‖ = r := by
        rw [norm_smul, s2_norm p, mul_one, Real.norm_of_nonneg hr.le]
      rw [h2] at h1
      linarith
    have ha : w.vCMB + (r • (p : EuclideanSpace ℝ (Fin 3)) - w.vCMB)
        = r • (p : EuclideanSpace ℝ (Fin 3)) := by abel
    have hb : w.vMat + (r • (p : EuclideanSpace ℝ (Fin 3)) - w.vCMB)
        = r • (p : EuclideanSpace ℝ (Fin 3)) := by
      rw [h]
      exact ha
    have hp : IsPeak (tempSeen w (r • (p : EuclideanSpace ℝ (Fin 3)) - w.vCMB)) p := by
      refine (temp_peak w _ p).mpr ?_
      rw [ha]
      exact peak_of_ray r hr.le p
    have hq : IsPeak (countSeen w (r • (p : EuclideanSpace ℝ (Fin 3)) - w.vCMB)) p := by
      refine (count_peak w _ p).mpr ?_
      rw [hb]
      exact peak_of_ray r hr.le p
    obtain ⟨s, t, _, _, hst⟩ := he' _ hu p p hp hq
    refine ⟨s - t, ?_⟩
    rw [sub_smul, hst]
    abel
  have key' : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      ∃ k : ℝ, (e : EuclideanSpace ℝ (Fin 3)) = k • v :=
    fun v hv => key ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨b, _⟩ : ∃ _b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), True :=
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ, trivial⟩
  have hn0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hn1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have horth : @inner ℝ _ _ (b 0) (b 1) = 0 :=
    b.orthonormal.2 (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨k0, h0⟩ := key' (b 0) hn0
  obtain ⟨k1, h1⟩ := key' (b 1) hn1
  have e1 : @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (b 1) = 0 := by
    rw [h0, real_inner_smul_left, horth, mul_zero]
  have e2 : @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (b 1) = k1 := by
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hn1, one_mul, mul_one]
  have hk : k1 = 0 := e2.symm.trans e1
  have h3 := s2_norm e
  rw [h1, hk, zero_smul, norm_zero] at h3
  exact zero_ne_one h3

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
