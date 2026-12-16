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
/-- The Ellis-Baldwin amplification factor of the number count dipole. -/
def EB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional CMB temperature contrast in direction `n`, as seen by an observer moving
with velocity `u` relative to us, to first order in v/c. -/
def tempContrast (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n / w.T0 - 1 + @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source count contrast in direction `n`, as seen by an observer moving
with velocity `u` relative to us, to first order in v/c. -/
def countContrast (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 + EB w * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a positive anisotropy floor `F` that no observer can beat, a unique observer
who attains it, and for that observer the two skies are exact negatives of each other. -/
def Result (w : World) : Prop :=
  ∃ (F : ℝ) (u : EuclideanSpace ℝ (Fin 3)),
    0 < F ∧ ‖u‖ < w.c ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
      F ≤ |tempContrast w v n| ∨ F ≤ |countContrast w v n|) ∧
    (∀ n : S2, |tempContrast w u n| ≤ F ∧ |countContrast w u n| ≤ F) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ n : S2, |tempContrast w v n| ≤ F ∧ |countContrast w v n| ≤ F) → v = u) ∧
    (∀ n : S2, countContrast w u n = - tempContrast w u n) ∧
    (∃ n : S2, tempContrast w u n = F) ∧
    2 * ‖w.vMat + u‖ < ‖w.vCMB + u‖

-- @@ Proof
lemma temp_eq (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    tempContrast w v n
      = @inner ℝ _ _ (w.vCMB + v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold tempContrast
  rw [w.cmb_kinematic, inner_add_left, mul_div_cancel_left₀ _ w.hT0.ne']
  ring

lemma count_eq (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    countContrast w v n
      = EB w * @inner ℝ _ _ (w.vMat + v) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  unfold countContrast
  rw [w.counts_ellisBaldwin, inner_add_left, mul_div_cancel_left₀ _ w.hnbar.ne']
  unfold EB
  ring

lemma EB_gt (w : World) : 2 < EB w := by
  unfold EB
  have h1 : 0 < 1 + w.alpha := by linarith [w.halpha]
  have h2 := mul_pos w.hx h1
  linarith

lemma exists_k (D : ℝ) (hD : 2 < D) : ∃ k : ℝ, 0 < k ∧ D * k = 1 - k := by
  have hp : (0 : ℝ) < 1 + D := by linarith
  refine ⟨(1 + D)⁻¹, inv_pos.2 hp, ?_⟩
  have h := mul_inv_cancel₀ hp.ne'
  linear_combination h

lemma div_mono {a b c : ℝ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  first
    | exact div_le_div_of_nonneg_right h hc.le
    | gcongr

lemma of_div_le {a b c : ℝ} (hc : 0 < c) (h : a / c ≤ b / c) : a ≤ b := by
  first
    | exact (div_le_div_iff_of_pos_right hc).1 h
    | (rw [div_le_div_iff₀ hc hc] at h
       nlinarith)

/-- A nonzero vector attains its norm against some direction on the sky. -/
lemma dir (a : EuclideanSpace ℝ (Fin 3)) (h : a ≠ 0) :
    ∃ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3)) = ‖a‖ := by
  have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h
  refine ⟨⟨‖a‖⁻¹ • a, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha]
  · show @inner ℝ _ _ a (‖a‖⁻¹ • a) = ‖a‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ ha, one_mul]

lemma norm_bound (a : EuclideanSpace ℝ (Fin 3)) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ n : S2, @inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3)) ≤ M) : ‖a‖ ≤ M := by
  by_cases h0 : a = 0
  · rw [h0, norm_zero]
    exact hM
  · obtain ⟨n, hn⟩ := dir a h0
    rw [← hn]
    exact h n

lemma inner_bound (a : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    |@inner ℝ _ _ a (n : EuclideanSpace ℝ (Fin 3))| ≤ ‖a‖ := by
  have h := abs_real_inner_le_norm a (n : EuclideanSpace ℝ (Fin 3))
  have hn : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 n.2
  rw [hn, mul_one] at h
  exact h

/-- Two balls that only touch meet in one point. -/
lemma pin (a d : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (hk : 0 < k) (h1 : 0 < 1 - k)
    (ha : ‖a‖ ≤ (1 - k) * ‖d‖) (hb : ‖a - d‖ ≤ k * ‖d‖) : a = (1 - k) • d := by
  have e1 := norm_sub_sq_real a d
  have e2 := norm_sub_sq_real a ((1 - k) • d)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg h1.le] at e2
  have a2 : ‖a‖ ^ 2 ≤ ((1 - k) * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have b2 : ‖a - d‖ ^ 2 ≤ (k * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [e1] at b2
  have m1 := mul_le_mul_of_nonneg_left a2 hk.le
  have m2 := mul_le_mul_of_nonneg_left b2 h1.le
  have z : ‖a - (1 - k) • d‖ ^ 2 ≤ 0 := by
    rw [e2]
    nlinarith [m1, m2]
  have z' : ‖a - (1 - k) • d‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm z (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 z')

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have h' : w.vMat ≠ w.vCMB := h
  have hD := EB_gt w
  have hD0 : 0 < EB w := by linarith
  have hc := w.hc
  obtain ⟨k, hk, hDk⟩ := exists_k (EB w) hD
  have h3k : 0 < 1 - 3 * k := by
    have := mul_pos (sub_pos.2 hD) hk
    nlinarith
  have h1k : 0 < 1 - k := by linarith
  have hd0 : w.vCMB - w.vMat ≠ 0 := sub_ne_zero.2 (Ne.symm h')
  have hd : 0 < ‖w.vCMB - w.vMat‖ := norm_pos_iff.2 hd0
  have hMpos : 0 < (1 - k) * ‖w.vCMB - w.vMat‖ := mul_pos h1k hd
  have hDkd : EB w * (k * ‖w.vCMB - w.vMat‖) = (1 - k) * ‖w.vCMB - w.vMat‖ := by
    rw [← hDk]
    ring
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3),
      u = -(k • w.vCMB + (1 - k) • w.vMat) := ⟨_, rfl⟩
  have hA : w.vCMB + u = (1 - k) • (w.vCMB - w.vMat) := by
    rw [hu]
    module
  have hB : w.vMat + u = (-k) • (w.vCMB - w.vMat) := by
    rw [hu]
    module
  have hunorm : ‖u‖ < w.c := by
    rw [hu, norm_neg]
    calc ‖k • w.vCMB + (1 - k) • w.vMat‖
        ≤ ‖k • w.vCMB‖ + ‖(1 - k) • w.vMat‖ := norm_add_le _ _
      _ = k * ‖w.vCMB‖ + (1 - k) * ‖w.vMat‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg h1k.le]
      _ < w.c := by
          nlinarith [mul_pos hk (sub_pos.2 w.hvCMB), mul_pos h1k (sub_pos.2 w.hvMat)]
  have hTu : ∀ n : S2, tempContrast w u n
      = (1 - k) * @inner ℝ _ _ (w.vCMB - w.vMat) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
    intro n
    rw [temp_eq, hA, real_inner_smul_left]
  have hNu : ∀ n : S2, countContrast w u n
      = -((1 - k) * @inner ℝ _ _ (w.vCMB - w.vMat) (n : EuclideanSpace ℝ (Fin 3)) / w.c) := by
    intro n
    rw [count_eq, hB, real_inner_smul_left, ← hDk]
    ring
  have hbd : ∀ n : S2,
      |(1 - k) * @inner ℝ _ _ (w.vCMB - w.vMat) (n : EuclideanSpace ℝ (Fin 3)) / w.c|
        ≤ (1 - k) * ‖w.vCMB - w.vMat‖ / w.c := by
    intro n
    rw [abs_div, abs_mul, abs_of_pos h1k, abs_of_pos hc]
    exact div_mono hc (mul_le_mul_of_nonneg_left (inner_bound _ n) h1k.le)
  refine ⟨(1 - k) * ‖w.vCMB - w.vMat‖ / w.c, u, div_pos hMpos hc, hunorm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the floor
    intro v
    by_cases h1 : (1 - k) * ‖w.vCMB - w.vMat‖ ≤ ‖w.vCMB + v‖
    · have hne : w.vCMB + v ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h1
        linarith
      obtain ⟨n, hn⟩ := dir _ hne
      refine ⟨n, Or.inl ?_⟩
      rw [temp_eq, hn]
      exact (div_mono hc h1).trans (le_abs_self _)
    · have h1' := not_le.1 h1
      have tri : ‖w.vCMB - w.vMat‖ ≤ ‖w.vCMB + v‖ + ‖w.vMat + v‖ := by
        have e : w.vCMB - w.vMat = (w.vCMB + v) - (w.vMat + v) := by abel
        calc ‖w.vCMB - w.vMat‖ = ‖(w.vCMB + v) - (w.vMat + v)‖ := congrArg norm e
          _ ≤ ‖w.vCMB + v‖ + ‖w.vMat + v‖ := norm_sub_le _ _
      have hq : k * ‖w.vCMB - w.vMat‖ < ‖w.vMat + v‖ := by nlinarith
      have h2 := mul_lt_mul_of_pos_left hq hD0
      rw [hDkd] at h2
      have hne : w.vMat + v ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hq
        have := mul_pos hk hd
        linarith
      obtain ⟨n, hn⟩ := dir _ hne
      refine ⟨n, Or.inr ?_⟩
      rw [count_eq, hn]
      exact (div_mono hc h2.le).trans (le_abs_self _)
  · -- the observer u stays within the floor
    intro n
    constructor
    · rw [hTu]
      exact hbd n
    · rw [hNu, abs_neg]
      exact hbd n
  · -- uniqueness
    intro v hv
    have ha : ‖w.vCMB + v‖ ≤ (1 - k) * ‖w.vCMB - w.vMat‖ := by
      apply norm_bound _ _ hMpos.le
      intro n
      have h1 := (le_abs_self _).trans (hv n).1
      rw [temp_eq] at h1
      exact of_div_le hc h1
    have hb : ‖w.vMat + v‖ ≤ k * ‖w.vCMB - w.vMat‖ := by
      apply norm_bound _ _ (mul_pos hk hd).le
      intro n
      have h1 := (le_abs_self _).trans (hv n).2
      rw [count_eq] at h1
      have h2 := of_div_le hc h1
      rw [← hDkd] at h2
      exact le_of_mul_le_mul_left h2 hD0
    have e : (w.vCMB + v) - (w.vCMB - w.vMat) = w.vMat + v := by abel
    have hb' : ‖(w.vCMB + v) - (w.vCMB - w.vMat)‖ ≤ k * ‖w.vCMB - w.vMat‖ := by
      rw [e]
      exact hb
    have hp := pin (w.vCMB + v) (w.vCMB - w.vMat) k hk h1k ha hb'
    exact add_left_cancel (hp.trans hA.symm)
  · -- mirror skies
    intro n
    rw [hNu, hTu]
  · -- the floor value is reached
    obtain ⟨n, hn⟩ := dir _ hd0
    refine ⟨n, ?_⟩
    rw [hTu, hn]
  · -- closer to the matter frame
    rw [hA, hB, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg h1k.le]
    nlinarith [mul_pos h3k hd]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  show w.vMat ≠ w.vCMB
  intro heq
  obtain ⟨F, u, hF, _, hfloor, _⟩ := hR
  obtain ⟨n, hn⟩ := hfloor (-w.vCMB)
  have hT : tempContrast w (-w.vCMB) n = 0 := by
    rw [temp_eq, add_neg_cancel, inner_zero_left, zero_div]
  have hN : countContrast w (-w.vCMB) n = 0 := by
    rw [count_eq, heq, add_neg_cancel, inner_zero_left, mul_zero, zero_div]
  rw [hT, hN, abs_zero] at hn
  rcases hn with h | h <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun hR => hw (reverse w hR)⟩
