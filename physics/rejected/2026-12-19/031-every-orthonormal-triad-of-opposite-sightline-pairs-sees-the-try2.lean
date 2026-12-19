-- @@ Hyp
/-- Euclidean dot product on ℝ³ (used for sky directions). -/
def dot (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

/-- `x` is a unit vector, i.e. a direction on the celestial sphere. -/
def IsUnit3 (x : Fin 3 → ℝ) : Prop := dot x x = 1

/-- A model universe. The speed of light, the reduced Planck constant and the vacuum
permittivity are positive constants. The fine-structure constant measured along a
line of sight is any function of the sky direction that is positive on unit
directions. The world does not say whether that function is constant or has a
dipole. -/
structure World : Type where
  c : ℝ
  hbar : ℝ
  eps0 : ℝ
  c_pos : 0 < c
  hbar_pos : 0 < hbar
  eps0_pos : 0 < eps0
  /-- fine-structure constant inferred from absorbers in sky direction `n` -/
  alpha : (Fin 3 → ℝ) → ℝ
  alpha_pos : ∀ n, IsUnit3 n → 0 < alpha n

/-- The elementary charge implied in direction `n`, from α = e² / (4π ε₀ ħ c). -/
def World.charge (w : World) (n : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n)

/-- Webb et al. (2010): α varies across the sky as a true dipole. There is a mean
value α₀ > 0, a nonzero dipole amplitude A and an axis d such that in every
direction n, α(n) = α₀ (1 + A cos θ), where cos θ = n · d. -/
def Hypothesis (w : World) : Prop :=
  ∃ α0 : ℝ, 0 < α0 ∧ ∃ A : ℝ, A ≠ 0 ∧ ∃ d : Fin 3 → ℝ, IsUnit3 d ∧
    ∀ n : Fin 3 → ℝ, IsUnit3 n → w.alpha n = α0 * (1 + A * dot n d)

/-- An example dipole profile for α. -/
def dipoleAlpha (n : Fin 3 → ℝ) : ℝ := (1 / 137 : ℝ) * (1 + (1 / 2) * dot n ![1, 0, 0])

theorem dipoleAlpha_pos : ∀ n, IsUnit3 n → 0 < dipoleAlpha n := by
  intro n hn
  unfold dipoleAlpha
  have key : dot n ![1, 0, 0] = n 0 := by simp [dot, Fin.sum_univ_three]
  rw [key]
  have h0 : n 0 * n 0 ≤ 1 := by
    have h := hn
    unfold IsUnit3 dot at h
    rw [Fin.sum_univ_three] at h
    nlinarith [mul_self_nonneg (n 1), mul_self_nonneg (n 2)]
  have h1 : -1 ≤ n 0 := by nlinarith [sq_nonneg (n 0 + 1)]
  nlinarith

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, dipoleAlpha, dipoleAlpha_pos⟩, ?_⟩
  refine ⟨1 / 137, by norm_num, 1 / 2, by norm_num, ![1, 0, 0], ?_, fun n _ => rfl⟩
  show dot ![1, 0, 0] ![1, 0, 0] = 1
  simp [dot, Fin.sum_univ_three]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨a0, ha0, A, hA, d, hd, h⟩
  have hd' : IsUnit3 (-d) := by
    have h' := hd
    unfold IsUnit3 dot at h' ⊢
    rw [Fin.sum_univ_three] at h' ⊢
    simp only [Pi.neg_apply]
    linear_combination h'
  have e2 : dot (-d) d = -1 := by
    have h' := hd
    unfold IsUnit3 dot at h'
    unfold dot
    rw [Fin.sum_univ_three] at h' ⊢
    simp only [Pi.neg_apply]
    linear_combination -h'
  have h1 := h d hd
  have h2 := h (-d) hd'
  change (1 / 137 : ℝ) = a0 * (1 + A * dot d d) at h1
  change (1 / 137 : ℝ) = a0 * (1 + A * dot (-d) d) at h2
  rw [show dot d d = 1 from hd] at h1
  rw [e2] at h2
  have hm : a0 * A = 0 := by linear_combination (h2 - h1) / 2
  rcases mul_eq_zero.mp hm with h3 | h3
  · linarith
  · exact hA h3

-- @@ Stmt
/-- `e` is an orthonormal triad of directions (three orthogonal pairs of sightlines). -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Sum over the triad of squared differences of α between opposite directions. -/
def antiDiff (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Sum over the triad of α in each direction plus α in the opposite direction. -/
def antiSum (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) + w.alpha (-(e i)))

/-- The anisotropy ratio antiDiff / antiSum² is the same for every orthonormal triad,
strictly positive, and below 1/9. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ K < 1 / 9 ∧
    ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → antiDiff w e = K * (antiSum w e) ^ 2

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_neg_right (x y : Fin 3 → ℝ) : dot x (-y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

lemma isUnit3_neg {x : Fin 3 → ℝ} (h : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 at *
  rw [dot_neg_left, dot_neg_right, neg_neg]
  exact h

lemma parseval (e : Fin 3 → Fin 3 → ℝ) (he : IsFrame e) (d : Fin 3 → ℝ) :
    ∑ i, dot (e i) d ^ 2 = dot d d := by
  have hM : Matrix.of e * Matrix.transpose (Matrix.of e) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact he i j
  have hT : Matrix.transpose (Matrix.of e) * Matrix.of e = 1 := by
    first
    | exact mul_eq_one_comm.mp hM
    | exact Matrix.mul_eq_one_comm.mp hM
    | exact (by
        rw [← Matrix.inv_eq_right_inv hM]
        exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hM))
    | exact (by
        have hinv := Matrix.inv_eq_right_inv hM
        rw [← hinv]
        exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hM))
  have c : ∀ j k, ∑ i, e i j * e i k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun hT j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using this
  have c00 : e 0 0 * e 0 0 + e 1 0 * e 1 0 + e 2 0 * e 2 0 = 1 := by
    have := c 0 0
    simpa [Fin.sum_univ_three] using this
  have c11 : e 0 1 * e 0 1 + e 1 1 * e 1 1 + e 2 1 * e 2 1 = 1 := by
    have := c 1 1
    simpa [Fin.sum_univ_three] using this
  have c22 : e 0 2 * e 0 2 + e 1 2 * e 1 2 + e 2 2 * e 2 2 = 1 := by
    have := c 2 2
    simpa [Fin.sum_univ_three] using this
  have c01 : e 0 0 * e 0 1 + e 1 0 * e 1 1 + e 2 0 * e 2 1 = 0 := by
    have := c 0 1
    simpa [Fin.sum_univ_three] using this
  have c02 : e 0 0 * e 0 2 + e 1 0 * e 1 2 + e 2 0 * e 2 2 = 0 := by
    have := c 0 2
    simpa [Fin.sum_univ_three] using this
  have c12 : e 0 1 * e 0 2 + e 1 1 * e 1 2 + e 2 1 * e 2 2 = 0 := by
    have := c 1 2
    simpa [Fin.sum_univ_three] using this
  simp only [dot, Fin.sum_univ_three]
  linear_combination d 0 * d 0 * c00 + d 1 * d 1 * c11 + d 2 * d 2 * c22
    + 2 * d 0 * d 1 * c01 + 2 * d 0 * d 2 * c02 + 2 * d 1 * d 2 * c12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, ha0, A, hA, d, hd, h⟩
  have hd1 : dot d d = 1 := hd
  have hdm : IsUnit3 (-d) := isUnit3_neg hd
  have h1 := h d hd
  have h2 := h (-d) hdm
  rw [hd1] at h1
  rw [dot_neg_left, hd1] at h2
  have hpos1 := w.alpha_pos d hd
  have hpos2 := w.alpha_pos (-d) hdm
  rw [h1] at hpos1
  rw [h2] at hpos2
  have hp : 0 < 1 + A := by nlinarith
  have hm : 0 < 1 - A := by nlinarith
  have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  refine ⟨A ^ 2 / 9, by positivity, by nlinarith [mul_pos hp hm], ?_⟩
  intro e he
  have hu : ∀ i, IsUnit3 (e i) := fun i => by
    show dot (e i) (e i) = 1
    have := he i i
    simpa using this
  have key : ∀ i, w.alpha (e i) - w.alpha (-(e i)) = 2 * α0 * A * dot (e i) d ∧
      w.alpha (e i) + w.alpha (-(e i)) = 2 * α0 := by
    intro i
    rw [h _ (hu i), h _ (isUnit3_neg (hu i)), dot_neg_left]
    constructor <;> ring
  have hs1 : ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2
      = (2 * α0 * A) ^ 2 * ∑ i, dot (e i) d ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [(key i).1]; ring)
  have hs2 : ∑ i, (w.alpha (e i) + w.alpha (-(e i))) = 6 * α0 := by
    rw [Finset.sum_congr rfl (fun i _ => (key i).2), Fin.sum_univ_three]
    ring
  unfold antiDiff antiSum
  rw [hs1, hs2, parseval e he d, hd1]
  ring

/-- The standard orthonormal triad. -/
def stdFrame : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma stdFrame_isFrame : IsFrame stdFrame := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stdFrame, dot, Fin.sum_univ_three]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨K, hK, -, hK2⟩
  have := hK2 stdFrame stdFrame_isFrame
  change ∑ i : Fin 3, ((1 : ℝ) / 137 - 1 / 137) ^ 2
      = K * (∑ i : Fin 3, ((1 : ℝ) / 137 + 1 / 137)) ^ 2 at this
  have e1 : ∑ i : Fin 3, ((1 : ℝ) / 137 - 1 / 137) ^ 2 = 0 := by
    rw [Fin.sum_univ_three]; norm_num
  have e2 : ∑ i : Fin 3, ((1 : ℝ) / 137 + 1 / 137) = 6 / 137 := by
    rw [Fin.sum_univ_three]; norm_num
  rw [e1, e2] at this
  have hpos : 0 < K * (6 / 137 : ℝ) ^ 2 := by positivity
  linarith
