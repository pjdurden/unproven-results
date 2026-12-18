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
/-- `e` is an orthonormal frame of three sky directions. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Antipodal anisotropy power of α seen along the six directions ±eᵢ of a frame. -/
def dipolePower (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Every orthonormal frame of sky directions sees the same strictly positive
antipodal anisotropy power in α. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → dipolePower w e = P

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  unfold dot
  simp [Finset.sum_neg_distrib]

lemma unit_neg {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 dot at *
  simpa using hx

lemma unit_of_frame {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (i : Fin 3) :
    IsUnit3 (e i) := by
  have := he i i
  simpa [IsUnit3] using this

lemma parseval {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (d : Fin 3 → ℝ) :
    ∑ i, dot (e i) d ^ 2 = dot d d := by
  have hM : (Matrix.of fun i j => e i j) * (Matrix.of fun i j => e i j).transpose
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have := he i j
    simp only [dot] at this
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Matrix.one_apply]
    first
    | exact this
    | simpa using this
  have hT : (Matrix.of fun i j => e i j).transpose * (Matrix.of fun i j => e i j)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    first
    | exact mul_eq_one_comm.mp hM
    | exact Matrix.mul_eq_one_comm.mp hM
    | (have h1 := Matrix.inv_eq_right_inv hM
       rw [← h1]
       exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hM))
  have g : ∀ j k, ∑ i, e i j * e i k = (1 : Matrix (Fin 3) (Fin 3) ℝ) j k := by
    intro j k
    have := congrFun (congrFun hT j) k
    rw [Matrix.mul_apply] at this
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using this
  have h00 := g 0 0
  have h01 := g 0 1
  have h02 := g 0 2
  have h11 := g 1 1
  have h12 := g 1 2
  have h22 := g 2 2
  simp [Fin.sum_univ_three, Matrix.one_apply] at h00 h01 h02 h11 h12 h22
  simp only [dot, Fin.sum_univ_three]
  linear_combination d 0 ^ 2 * h00 + d 1 ^ 2 * h11 + d 2 ^ 2 * h22
    + 2 * d 0 * d 1 * h01 + 2 * d 0 * d 2 * h02 + 2 * d 1 * d 2 * h12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  refine ⟨4 * α0 ^ 2 * A ^ 2,
    mul_pos (mul_pos (by norm_num) (pow_pos hα0 2))
      (lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))), ?_⟩
  intro e he
  unfold dipolePower
  have key : ∀ i, w.alpha (e i) - w.alpha (-(e i)) = 2 * α0 * A * dot (e i) d := by
    intro i
    rw [h _ (unit_of_frame he i), h _ (unit_neg (unit_of_frame he i)), dot_neg_left]
    ring
  simp only [key]
  have hs : ∑ i, (2 * α0 * A * dot (e i) d) ^ 2
      = 4 * α0 ^ 2 * A ^ 2 * ∑ i, dot (e i) d ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, parseval he d, show dot d d = 1 from hd]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨P, hP, hall⟩
  have hfr : IsFrame (fun i j => if i = j then (1 : ℝ) else 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, Fin.sum_univ_three]
  have := hall _ hfr
  simp [dipolePower] at this
  linarith
