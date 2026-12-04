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
/-- `u` is an orthonormal triad of sight lines: three mutually perpendicular unit
directions on the sky. -/
def OrthoFrame (u : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (u i) (u j) = if i = j then 1 else 0

/-- Along every orthonormal triad of sight lines, the sum over the three axes of the
squared front-back difference of α is one and the same strictly positive number. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ u : Fin 3 → Fin 3 → ℝ, OrthoFrame u →
    ∑ i, (w.alpha (u i) - w.alpha (-(u i))) ^ 2 = P

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  unfold dot
  simp only [Fin.sum_univ_three, Pi.neg_apply]
  ring

lemma dot_neg_neg (x : Fin 3 → ℝ) : dot (-x) (-x) = dot x x := by
  unfold dot
  simp only [Fin.sum_univ_three, Pi.neg_apply]
  ring

lemma frame_cols (u : Fin 3 → Fin 3 → ℝ) (hu : OrthoFrame u) (k l : Fin 3) :
    ∑ i, u i k * u i l = if k = l then 1 else 0 := by
  have hU : Matrix.of u * (Matrix.of u).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hu i j
    unfold dot at h
    simpa [Matrix.transpose_apply] using h
  have hT : (Matrix.of u).transpose * Matrix.of u = 1 := by
    first
      | exact Matrix.mul_eq_one_comm.mp hU
      | exact mul_eq_one_comm.mp hU
      | (rw [← Matrix.inv_eq_right_inv hU]
         exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hU))
  have h : ((Matrix.of u).transpose * Matrix.of u) k l
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) k l := by
    rw [hT]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.transpose_apply] using h

lemma frame_sum (u : Fin 3 → Fin 3 → ℝ) (hu : OrthoFrame u) (d : Fin 3 → ℝ) :
    ∑ i, dot (u i) d ^ 2 = dot d d := by
  have h00 : u 0 0 * u 0 0 + u 1 0 * u 1 0 + u 2 0 * u 2 0 = 1 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 0 0
  have h11 : u 0 1 * u 0 1 + u 1 1 * u 1 1 + u 2 1 * u 2 1 = 1 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 1 1
  have h22 : u 0 2 * u 0 2 + u 1 2 * u 1 2 + u 2 2 * u 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 2 2
  have h01 : u 0 0 * u 0 1 + u 1 0 * u 1 1 + u 2 0 * u 2 1 = 0 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 0 1
  have h02 : u 0 0 * u 0 2 + u 1 0 * u 1 2 + u 2 0 * u 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 0 2
  have h12 : u 0 1 * u 0 2 + u 1 1 * u 1 2 + u 2 1 * u 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using frame_cols u hu 1 2
  unfold dot
  simp only [Fin.sum_univ_three]
  linear_combination d 0 * d 0 * h00 + d 1 * d 1 * h11 + d 2 * d 2 * h22
    + 2 * d 0 * d 1 * h01 + 2 * d 0 * d 2 * h02 + 2 * d 1 * d 2 * h12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨α0, h0, A, hA, d, hd, h⟩ := hw
  have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  have hP : 0 < 4 * α0 ^ 2 * A ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos h0 2)) hA2
  refine ⟨4 * α0 ^ 2 * A ^ 2, hP, fun u hu => ?_⟩
  have hunit : ∀ i, IsUnit3 (u i) := by
    intro i
    show dot (u i) (u i) = 1
    simpa using hu i i
  have hnunit : ∀ i, IsUnit3 (-(u i)) := by
    intro i
    show dot (-(u i)) (-(u i)) = 1
    rw [dot_neg_neg]
    exact hunit i
  have key : ∀ i, (w.alpha (u i) - w.alpha (-(u i))) ^ 2
      = 4 * α0 ^ 2 * A ^ 2 * dot (u i) d ^ 2 := by
    intro i
    rw [h (u i) (hunit i), h (-(u i)) (hnunit i), dot_neg_left]
    ring
  rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, frame_sum u hu d,
    show dot d d = 1 from hd, mul_one]

def stdFrame : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0

lemma stdFrame_ortho : OrthoFrame stdFrame := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dot, stdFrame]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨P, hP, hR⟩
  have h := hR stdFrame stdFrame_ortho
  norm_num at h
  linarith
