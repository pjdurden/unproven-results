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

/-- CMB temperature map seen by an observer moving with extra velocity `u` relative to us
(first order in v/c). For `u = 0` this is the world's own CMB map. -/
def boostTemp (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source-count map seen by an observer moving with extra velocity `u` relative to us. -/
def boostCounts (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- A single positive gap `δ` such that every observer, whatever its velocity, finds a
direction in which the CMB or the source counts deviate fractionally by at least `δ`. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |boostTemp w u n / w.T0 - 1| ∨ δ ≤ |boostCounts w u n / w.nbar - 1|

-- @@ Proof
lemma div_le_div_pos {p q c : ℝ} (hc : 0 < c) (h : p ≤ q) : p / c ≤ q / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)

lemma eb_ge_two (w : World) : 2 ≤ ebFactor w := by
  unfold ebFactor
  have := mul_pos w.hx (add_pos one_pos w.halpha)
  linarith

lemma tempDev (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    boostTemp w u n / w.T0 - 1
      = @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have h : w.T0 ≠ 0 := w.hT0.ne'
  unfold boostTemp
  rw [mul_comm w.T0, mul_div_assoc, div_self h, mul_one]
  ring

lemma countsDev (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) :
    boostCounts w u n / w.nbar - 1
      = ebFactor w * @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c := by
  have h : w.nbar ≠ 0 := w.hnbar.ne'
  unfold boostCounts
  rw [mul_comm w.nbar, mul_div_assoc, div_self h, mul_one]
  ring

lemma split_real {a r c K : ℝ} (hr : 0 < r) (hc : 0 < c) (hK : 2 ≤ K) :
    r / (2 * c) ≤ |a / c| ∨ r / (2 * c) ≤ |K * (a + r) / c| := by
  have hr2 : r / (2 * c) = (r / 2) / c := by rw [div_div]
  rw [hr2]
  by_cases h : r / 2 ≤ |a|
  · left
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_pos hc h
  · right
    have h' : |a| < r / 2 := not_le.mp h
    have ha := neg_abs_le a
    have hpos : 0 < a + r := by linarith
    have hprod : r / 2 ≤ K * (a + r) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) hpos.le]
    rw [abs_div, abs_of_pos hc, abs_of_pos (mul_pos (by linarith) hpos)]
    exact div_le_div_pos hc hprod

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hd : w.vMat - w.vCMB ≠ 0 := sub_ne_zero.mpr hw
  have hdn : 0 < ‖w.vMat - w.vCMB‖ := norm_pos_iff.mpr hd
  have hc := w.hc
  have hmem : ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB)
      ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    first
      | rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hdn.ne']
      | simp [norm_smul, hdn.ne']
  obtain ⟨n, hncoe⟩ : ∃ n : S2, (n : EuclideanSpace ℝ (Fin 3))
      = ‖w.vMat - w.vCMB‖⁻¹ • (w.vMat - w.vCMB) := ⟨⟨_, hmem⟩, rfl⟩
  have hin : @inner ℝ _ _ (w.vMat - w.vCMB) (n : EuclideanSpace ℝ (Fin 3))
      = ‖w.vMat - w.vCMB‖ := by
    rw [hncoe]
    first
      | rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hdn.ne', one_mul]
      | (simp [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp)
  refine ⟨‖w.vMat - w.vCMB‖ / (2 * w.c), div_pos hdn (mul_pos two_pos hc), ?_⟩
  intro u
  have hsplit : w.vMat + u = (w.vCMB + u) + (w.vMat - w.vCMB) := by abel
  have hb : @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3))
      = @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3))
        + ‖w.vMat - w.vCMB‖ := by
    rw [hsplit, inner_add_left, hin]
  refine ⟨n, ?_⟩
  rw [tempDev, countsDev, hb]
  exact split_real hdn hc (eb_ge_two w)

theorem needs : ∃ w, ¬ Result w := by
  have hC : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
  refine ⟨mkWorld 0 0 hC hC, ?_⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨n, hn⟩ := h 0
  rw [tempDev, countsDev] at hn
  simp [mkWorld, ebFactor] at hn
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  obtain ⟨δ, hδ, h⟩ := hR
  unfold Hypothesis
  intro heq
  obtain ⟨n, hn⟩ := h (-w.vCMB)
  rw [tempDev, countsDev, heq] at hn
  simp at hn
  linarith
