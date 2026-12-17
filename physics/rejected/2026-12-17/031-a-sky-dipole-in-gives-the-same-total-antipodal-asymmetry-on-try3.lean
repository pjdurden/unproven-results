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
/-- Three sky directions that are mutually perpendicular unit vectors. -/
def Orthonormal3 (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Every orthogonal triad of antipodal sightline pairs gives the same positive
total squared asymmetry of α. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : Fin 3 → Fin 3 → ℝ, Orthonormal3 e →
    ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2 = K

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  unfold dot
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma unit_neg (x : Fin 3 → ℝ) (h : IsUnit3 x) : IsUnit3 (-x) := by
  show dot (-x) (-x) = 1
  unfold dot
  simp only [Pi.neg_apply, neg_mul_neg]
  exact h

lemma parseval (e : Fin 3 → Fin 3 → ℝ) (he : Orthonormal3 e) (d : Fin 3 → ℝ) :
    ∑ i, (dot (e i) d) ^ 2 = dot d d := by
  have h1 : (Matrix.of e) * (Matrix.of e).transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have := he i j
    unfold dot at this
    exact this
  have h2 : (Matrix.of e).transpose * (Matrix.of e) = 1 := by
    have hinv : (Matrix.of e)⁻¹ = (Matrix.of e).transpose := Matrix.inv_eq_right_inv h1
    rw [← hinv]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h1)
  have c : ∀ j k : Fin 3,
      e 0 j * e 0 k + e 1 j * e 1 k + e 2 j * e 2 k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun h2 j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three] at this
    exact this
  have c00 : e 0 0 * e 0 0 + e 1 0 * e 1 0 + e 2 0 * e 2 0 = 1 := by
    simpa using c 0 0
  have c11 : e 0 1 * e 0 1 + e 1 1 * e 1 1 + e 2 1 * e 2 1 = 1 := by
    simpa using c 1 1
  have c22 : e 0 2 * e 0 2 + e 1 2 * e 1 2 + e 2 2 * e 2 2 = 1 := by
    simpa using c 2 2
  have c01 : e 0 0 * e 0 1 + e 1 0 * e 1 1 + e 2 0 * e 2 1 = 0 := by
    simpa using c 0 1
  have c02 : e 0 0 * e 0 2 + e 1 0 * e 1 2 + e 2 0 * e 2 2 = 0 := by
    simpa using c 0 2
  have c12 : e 0 1 * e 0 2 + e 1 1 * e 1 2 + e 2 1 * e 2 2 = 0 := by
    simpa using c 1 2
  unfold dot
  simp only [Fin.sum_univ_three]
  linear_combination d 0 ^ 2 * c00 + d 1 ^ 2 * c11 + d 2 ^ 2 * c22
    + 2 * d 0 * d 1 * c01 + 2 * d 0 * d 2 * c02 + 2 * d 1 * d 2 * c12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a0, ha0, A, hA, d, hd, h⟩
  have hA2 : 0 < A ^ 2 := by
    rcases lt_or_gt_of_ne hA with h' | h' <;> nlinarith
  have hK : 0 < 4 * a0 ^ 2 * A ^ 2 := by
    have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos ha0 2)) hA2
    linarith
  refine ⟨4 * a0 ^ 2 * A ^ 2, hK, ?_⟩
  intro e he
  have key : ∀ i, w.alpha (e i) - w.alpha (-(e i)) = 2 * a0 * A * dot (e i) d := by
    intro i
    have hu : IsUnit3 (e i) := by
      show dot (e i) (e i) = 1
      have := he i i
      simpa using this
    rw [h _ hu, h _ (unit_neg _ hu), dot_neg_left]
    ring
  simp only [key]
  have hp := parseval e he d
  have hs : (∑ i, (2 * a0 * A * dot (e i) d) ^ 2)
      = 4 * a0 ^ 2 * A ^ 2 * ∑ i, (dot (e i) d) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hs, hp, show dot d d = 1 from hd]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨K, hK, h⟩
  have hE : Orthonormal3 (fun i j => if i = j then (1:ℝ) else 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot]
  have := h _ hE
  change ∑ i : Fin 3, ((1 / 137 : ℝ) - 1 / 137) ^ 2 = K at this
  norm_num at this
  linarith
