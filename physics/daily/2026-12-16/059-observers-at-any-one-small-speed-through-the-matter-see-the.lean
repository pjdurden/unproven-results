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
/-- Three dimensional velocity space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- CMB temperature in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c. -/
def tempSeen (w : World) (u : E3) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ u (n : E3) / w.c

/-- Source counts in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c, with the Ellis-Baldwin amplitude. -/
def countSeen (w : World) (u : E3) (n : S2) : ℝ :=
  w.counts n + w.nbar * ((2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : E3) / w.c)

/-- `p` is the one and only point of the sky where the map `f` is largest. -/
def SolePeak (f : S2 → ℝ) (p : S2) : Prop := ∀ n : S2, n ≠ p → f n < f p

/-- For every small enough speed `δ` and every angle `θ` from 0 to 180 degrees, some observer
slower than light relative to us, moving at speed exactly `δ` relative to the matter frame,
sees the hottest CMB point and the richest source point exactly `θ` apart. -/
def Result (w : World) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      ∃ u : E3, ‖u‖ < w.c ∧ ‖w.vMat + u‖ = δ ∧
        ∃ p q : S2, SolePeak (tempSeen w u) p ∧ SolePeak (countSeen w u) q ∧
          InnerProductGeometry.angle (p : E3) (q : E3) = θ

-- @@ Proof
theorem scale_lt {k a b : ℝ} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem unscale_lt {k a b : ℝ} (hk : 0 < k) (h : k * a < k * b) : a < b := by
  by_contra hc
  have hc' : b ≤ a := not_lt.mp hc
  nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hc')]

theorem norm_S2 (p : S2) : ‖(p : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2

theorem tempSeen_eq (w : World) (u : E3) (n : S2) :
    tempSeen w u n = w.T0 + w.T0 / w.c * @inner ℝ _ _ (w.vCMB + u) (n : E3) := by
  unfold tempSeen
  rw [w.cmb_kinematic, inner_add_left]
  ring

theorem countSeen_eq (w : World) (u : E3) (n : S2) :
    countSeen w u n = w.nbar + w.nbar * (2 + w.x * (1 + w.alpha)) / w.c *
      @inner ℝ _ _ (w.vMat + u) (n : E3) := by
  unfold countSeen
  rw [w.counts_ellisBaldwin, inner_add_left]
  ring

theorem temp_coeff_pos (w : World) : 0 < w.T0 / w.c := div_pos w.hT0 w.hc

theorem count_coeff_pos (w : World) :
    0 < w.nbar * (2 + w.x * (1 + w.alpha)) / w.c := by
  have h : 0 < 2 + w.x * (1 + w.alpha) := by
    nlinarith [mul_pos w.hx w.halpha, w.hx]
  exact div_pos (mul_pos w.hnbar h) w.hc

/-- The point of the sky towards which a nonzero vector points. -/
def poleOf (v : E3) (hv : v ≠ 0) : S2 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

theorem inner_lt_pole (v : E3) (hv : v ≠ 0) (p n : S2)
    (hp : (p : E3) = ‖v‖⁻¹ • v) (hn : n ≠ p) :
    @inner ℝ _ _ v (n : E3) < @inner ℝ _ _ v (p : E3) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvp : ‖v‖ • (p : E3) = v := by
    rw [hp, smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
  have hp1 := norm_S2 p
  have hn1 := norm_S2 n
  have hne : (p : E3) ≠ (n : E3) := fun h => hn (Subtype.ext h.symm)
  have hpos : 0 < ‖(p : E3) - (n : E3)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : 0 < ‖(p : E3) - (n : E3)‖ ^ 2 := pow_pos hpos 2
  rw [norm_sub_sq_real, hp1, hn1] at hlt
  have hpp : @inner ℝ _ _ (p : E3) (p : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, hp1]
    norm_num
  have key : ∀ m : E3, @inner ℝ _ _ v m = ‖v‖ * @inner ℝ _ _ (p : E3) m := by
    intro m
    have h := real_inner_smul_left (p : E3) m ‖v‖
    rw [hvp] at h
    exact h
  have h1 := key (n : E3)
  have h2 := key (p : E3)
  rw [h1, h2, hpp]
  exact scale_lt hv0 (by linarith)

theorem temp_peak (w : World) (u : E3) (h : w.vCMB + u ≠ 0) :
    SolePeak (tempSeen w u) (poleOf (w.vCMB + u) h) := by
  intro n hn
  have e1 := tempSeen_eq w u n
  have e2 := tempSeen_eq w u (poleOf (w.vCMB + u) h)
  have h1 := inner_lt_pole (w.vCMB + u) h (poleOf (w.vCMB + u) h) n rfl hn
  have h3 := scale_lt (temp_coeff_pos w) h1
  rw [e1, e2]
  linarith

theorem count_peak (w : World) (u : E3) (h : w.vMat + u ≠ 0) :
    SolePeak (countSeen w u) (poleOf (w.vMat + u) h) := by
  intro n hn
  have e1 := countSeen_eq w u n
  have e2 := countSeen_eq w u (poleOf (w.vMat + u) h)
  have h1 := inner_lt_pole (w.vMat + u) h (poleOf (w.vMat + u) h) n rfl hn
  have h3 := scale_lt (count_coeff_pos w) h1
  rw [e1, e2]
  linarith

theorem angle_poles (a b : E3) (ha : a ≠ 0) (hb : b ≠ 0) :
    InnerProductGeometry.angle (poleOf a ha : E3) (poleOf b hb : E3)
      = InnerProductGeometry.angle a b := by
  have ha0 : 0 < ‖a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr ha)
  have hb0 : 0 < ‖b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hb)
  show InnerProductGeometry.angle (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = _
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha0,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hb0]

theorem rank_E3 : 1 < Module.rank ℝ E3 := by
  have h : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [← Module.finrank_eq_rank, h]
  exact_mod_cast (by norm_num : (1 : ℕ) < 3)

theorem ne_zero_of_speed {b : E3} {δ : ℝ} (hδ : 0 < δ) (hb : ‖b‖ = δ) : b ≠ 0 := by
  intro h
  rw [h, norm_zero] at hb
  linarith

theorem add_ne_zero_of_speed {b D : E3} {δ : ℝ} (hδD : δ < ‖D‖) (hb : ‖b‖ = δ) :
    b + D ≠ 0 := by
  intro h
  have h2 : b = -D := eq_neg_of_add_eq_zero_left h
  rw [h2, norm_neg] at hb
  linarith

theorem angle_continuousOn (D : E3) (δ : ℝ) (hδ : 0 < δ) (hδD : δ < ‖D‖) :
    ContinuousOn (fun b : E3 => InnerProductGeometry.angle (b + D) b)
      (Metric.sphere (0 : E3) δ) := by
  have hin : Continuous (fun b : E3 => @inner ℝ _ _ (b + D) b) := by
    first
    | fun_prop
    | exact Continuous.inner (by fun_prop) (by fun_prop)
    | exact Continuous.inner ℝ (by fun_prop) (by fun_prop)
  have hno : Continuous (fun b : E3 => ‖b + D‖ * ‖b‖) :=
    ((continuous_id.add continuous_const).norm).mul continuous_norm
  have hne : ∀ b ∈ Metric.sphere (0 : E3) δ, ‖b + D‖ * ‖b‖ ≠ 0 := by
    intro b hb
    have hb' : ‖b‖ = δ := mem_sphere_zero_iff_norm.mp hb
    exact mul_ne_zero (norm_ne_zero_iff.mpr (add_ne_zero_of_speed hδD hb'))
      (norm_ne_zero_iff.mpr (ne_zero_of_speed hδ hb'))
  have hq : ContinuousOn (fun b : E3 => @inner ℝ _ _ (b + D) b / (‖b + D‖ * ‖b‖))
      (Metric.sphere (0 : E3) δ) :=
    ContinuousOn.div hin.continuousOn hno.continuousOn hne
  exact Real.continuous_arccos.comp_continuousOn hq

/-- On a sphere of velocities of radius `δ < ‖D‖`, the angle between `b + D` and `b`
takes every value from 0 to pi. -/
theorem every_angle (D : E3) (hD : D ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hδD : δ < ‖D‖)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ∃ b : E3, ‖b‖ = δ ∧ InnerProductGeometry.angle (b + D) b = θ := by
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hDne : ‖D‖ ≠ 0 := hDn.ne'
  obtain ⟨t, ht0, ht1, htn⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * ‖D‖ = δ :=
    ⟨δ / ‖D‖, div_pos hδ hDn, (div_lt_one hDn).mpr hδD, by field_simp⟩
  have hn0 : ‖t • D‖ = δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, htn]
  have hn1 : ‖(-t) • D‖ = δ := by
    rw [neg_smul, norm_neg, hn0]
  have hzero : InnerProductGeometry.angle (t • D + D) (t • D) = 0 := by
    have e : t • D + D = (t + 1) • D := by rw [add_smul, one_smul]
    have ht2 : 0 < t + 1 := by linarith
    rw [e, InnerProductGeometry.angle_smul_left_of_pos _ _ ht2,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht0,
      InnerProductGeometry.angle_self hD]
  have hpi : InnerProductGeometry.angle ((-t) • D + D) ((-t) • D) = Real.pi := by
    have e1 : (-t) • D + D = (1 - t) • D := by
      rw [sub_smul, one_smul, neg_smul]
      abel
    have e2 : (-t) • D = t • (-D) := by rw [smul_neg, neg_smul]
    have ht2 : 0 < 1 - t := by linarith
    rw [e1, e2, InnerProductGeometry.angle_smul_left_of_pos _ _ ht2,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht0,
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hD, sub_zero]
  have hm0 : t • D ∈ Metric.sphere (0 : E3) δ := mem_sphere_zero_iff_norm.mpr hn0
  have hm1 : (-t) • D ∈ Metric.sphere (0 : E3) δ := mem_sphere_zero_iff_norm.mpr hn1
  have himg := (isPreconnected_sphere rank_E3 (0 : E3) δ).intermediate_value hm0 hm1
    (angle_continuousOn D δ hδ hδD)
  have hmem : θ ∈ Set.Icc
      ((fun b : E3 => InnerProductGeometry.angle (b + D) b) (t • D))
      ((fun b : E3 => InnerProductGeometry.angle (b + D) b) ((-t) • D)) := by
    constructor
    · show InnerProductGeometry.angle (t • D + D) (t • D) ≤ θ
      rw [hzero]
      exact h0
    · show θ ≤ InnerProductGeometry.angle ((-t) • D + D) ((-t) • D)
      rw [hpi]
      exact h1
  obtain ⟨b, hb, hbθ⟩ := himg hmem
  exact ⟨b, mem_sphere_zero_iff_norm.mp hb, hbθ⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hD : w.vCMB - w.vMat ≠ 0 := sub_ne_zero.mpr (fun h => hw h.symm)
  refine ⟨min ‖w.vCMB - w.vMat‖ (w.c - ‖w.vMat‖),
    lt_min (norm_pos_iff.mpr hD) (sub_pos.mpr w.hvMat), ?_⟩
  intro δ hδ hδm θ h0 h1
  have hd1 : δ < ‖w.vCMB - w.vMat‖ := lt_of_lt_of_le hδm (min_le_left _ _)
  have hd2 : δ < w.c - ‖w.vMat‖ := lt_of_lt_of_le hδm (min_le_right _ _)
  obtain ⟨b, hb, hang⟩ := every_angle (w.vCMB - w.vMat) hD δ hδ hd1 θ h0 h1
  have eM : w.vMat + (b - w.vMat) = b := by abel
  have eC : w.vCMB + (b - w.vMat) = b + (w.vCMB - w.vMat) := by abel
  have hnM : w.vMat + (b - w.vMat) ≠ 0 := by
    rw [eM]
    exact ne_zero_of_speed hδ hb
  have hnC : w.vCMB + (b - w.vMat) ≠ 0 := by
    rw [eC]
    exact add_ne_zero_of_speed hd1 hb
  have hspeed : ‖b - w.vMat‖ < w.c := by
    have h := norm_sub_le b w.vMat
    rw [hb] at h
    linarith
  have hmat : ‖w.vMat + (b - w.vMat)‖ = δ := by
    rw [eM]
    exact hb
  refine ⟨b - w.vMat, hspeed, hmat, poleOf _ hnC, poleOf _ hnM,
    temp_peak w _ hnC, count_peak w _ hnM, ?_⟩
  rw [angle_poles, eC, eM]
  exact hang

/-- With a shared rest frame the two sole peaks always coincide. -/
theorem shared_peak (w : World) (h : w.vMat = w.vCMB) (u : E3) (p q : S2)
    (hp : SolePeak (tempSeen w u) p) (hq : SolePeak (countSeen w u) q) : p = q := by
  by_contra hne
  have h1 := hp q (fun e => hne e.symm)
  have h2 := hq p hne
  have t1 := tempSeen_eq w u q
  have t2 := tempSeen_eq w u p
  have c1 := countSeen_eq w u p
  have c2 := countSeen_eq w u q
  rw [t1, t2] at h1
  rw [c1, c2, h] at h2
  have h3 := unscale_lt (temp_coeff_pos w) (lt_of_add_lt_add_left h1)
  have h4 := unscale_lt (count_coeff_pos w) (lt_of_add_lt_add_left h2)
  exact lt_asymm h3 h4

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨δ₀, hδ₀, H⟩
  obtain ⟨u, _, _, p, q, hp, hq, hang⟩ :=
    H (δ₀ / 2) (by linarith) (by linarith) Real.pi Real.pi_pos.le le_rfl
  have hpq : p = q := shared_peak (mkWorld 0 0 hC hC) rfl u p q hp hq
  have hq0 : (q : E3) ≠ 0 := by
    intro h
    have h2 := norm_S2 q
    rw [h, norm_zero] at h2
    norm_num at h2
  rw [hpq, InnerProductGeometry.angle_self hq0] at hang
  exact Real.pi_pos.ne hang
