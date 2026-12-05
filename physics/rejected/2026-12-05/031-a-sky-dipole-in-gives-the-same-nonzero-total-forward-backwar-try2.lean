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
/-- Three mutually perpendicular unit sky directions. -/
def IsFrame (u v x : Fin 3 → ℝ) : Prop :=
  IsUnit3 u ∧ IsUnit3 v ∧ IsUnit3 x ∧ dot u v = 0 ∧ dot u x = 0 ∧ dot v x = 0

/-- The summed squared forward/backward asymmetry of α over any orthogonal triad of
sightlines is one and the same positive number, whatever the triad. -/
def Result (w : World) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u v x : Fin 3 → ℝ, IsFrame u v x →
    (w.alpha u - w.alpha (-u)) ^ 2 + (w.alpha v - w.alpha (-v)) ^ 2
      + (w.alpha x - w.alpha (-x)) ^ 2 = C

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = -dot x y := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma isUnit3_neg {x : Fin 3 → ℝ} (h : IsUnit3 x) : IsUnit3 (-x) := by
  have h' := h
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

lemma frame_parseval (u v x d : Fin 3 → ℝ) (hu : dot u u = 1) (hv : dot v v = 1)
    (hx : dot x x = 1) (huv : dot u v = 0) (hux : dot u x = 0) (hvx : dot v x = 0) :
    dot u d ^ 2 + dot v d ^ 2 + dot x d ^ 2 = dot d d := by
  simp only [dot, Fin.sum_univ_three] at hu hv hx huv hux hvx ⊢
  have h1 : (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ)
      * Matrix.transpose (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
        Matrix.transpose_apply] <;> linarith
  have h2 : Matrix.transpose (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ)
      * (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    first
      | (letI := Matrix.invertibleOfRightInverse
            (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ) _ h1
         exact invOf_mul_self (Matrix.of ![u, v, x] : Matrix (Fin 3) (Fin 3) ℝ))
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.mp h1
  have e00 : u 0 * u 0 + v 0 * v 0 + x 0 * x 0 = 1 := by
    have := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  have e11 : u 1 * u 1 + v 1 * v 1 + x 1 * x 1 = 1 := by
    have := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  have e22 : u 2 * u 2 + v 2 * v 2 + x 2 * x 2 = 1 := by
    have := congrFun (congrFun h2 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  have e01 : u 0 * u 1 + v 0 * v 1 + x 0 * x 1 = 0 := by
    have := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  have e02 : u 0 * u 2 + v 0 * v 2 + x 0 * x 2 = 0 := by
    have := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  have e12 : u 1 * u 2 + v 1 * v 2 + x 1 * x 2 = 0 := by
    have := congrFun (congrFun h2 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] at this
    linarith
  linear_combination d 0 * d 0 * e00 + d 1 * d 1 * e11 + d 2 * d 2 * e22
    + 2 * d 0 * d 1 * e01 + 2 * d 0 * d 2 * e02 + 2 * d 1 * d 2 * e12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  refine ⟨4 * α0 ^ 2 * A ^ 2, mul_pos (mul_pos (by norm_num) (pow_pos hα0 2)) hA2, ?_⟩
  rintro u v x ⟨hu, hv, hx, huv, hux, hvx⟩
  have key := frame_parseval u v x d hu hv hx huv hux hvx
  rw [show dot d d = 1 from hd] at key
  rw [h u hu, h (-u) (isUnit3_neg hu), h v hv, h (-v) (isUnit3_neg hv),
    h x hx, h (-x) (isUnit3_neg hx)]
  simp only [dot_neg_left]
  linear_combination (4 * α0 ^ 2 * A ^ 2) * key

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨C, hC, h⟩
  have hf : IsFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [IsUnit3, dot, Fin.sum_univ_three]
  have h0 := h _ _ _ hf
  simp at h0
  linarith
