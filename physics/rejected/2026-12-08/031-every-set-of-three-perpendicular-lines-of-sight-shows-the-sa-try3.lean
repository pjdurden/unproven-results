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
def Triad (e0 e1 e2 : Fin 3 → ℝ) : Prop :=
  IsUnit3 e0 ∧ IsUnit3 e1 ∧ IsUnit3 e2 ∧
    dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0

/-- Difference between α seen in direction `n` and in the opposite direction. -/
def antipodalGap (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Result: the summed squared antipodal asymmetry of α over any orthogonal triad of
lines of sight is one and the same strictly positive number. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e0 e1 e2 : Fin 3 → ℝ, Triad e0 e1 e2 →
    antipodalGap w e0 ^ 2 + antipodalGap w e1 ^ 2 + antipodalGap w e2 ^ 2 = K

-- @@ Proof
theorem dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem unit_neg {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 at *
  simpa only [dot, Pi.neg_apply, neg_mul_neg] using hx

/-- The matrix whose rows are the three given vectors. -/
def triad (e0 e1 e2 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e0, e1, e2]

theorem parseval3 (e0 e1 e2 d : Fin 3 → ℝ) (ht : Triad e0 e1 e2) :
    dot e0 d ^ 2 + dot e1 d ^ 2 + dot e2 d ^ 2 = dot d d := by
  obtain ⟨u0, u1, u2, o01, o02, o12⟩ := ht
  have hT : triad e0 e1 e2 * Matrix.transpose (triad e0 e1 e2) = 1 := by
    simp only [IsUnit3, dot, Fin.sum_univ_three] at u0 u1 u2 o01 o02 o12
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply] <;>
      first
      | linear_combination u0
      | linear_combination u1
      | linear_combination u2
      | linear_combination o01
      | linear_combination o02
      | linear_combination o12
  have hT' : Matrix.transpose (triad e0 e1 e2) * triad e0 e1 e2 = 1 := by
    first
    | exact mul_eq_one_comm.mp hT
    | exact Matrix.mul_eq_one_comm.mp hT
    | exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hT
    | exact Matrix.mul_eq_one_symm hT
    | exact mul_eq_one_symm hT
  have h00 : e0 0 * e0 0 + e1 0 * e1 0 + e2 0 * e2 0 = 1 := by
    have := congrFun (congrFun hT' 0) 0
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  have h11 : e0 1 * e0 1 + e1 1 * e1 1 + e2 1 * e2 1 = 1 := by
    have := congrFun (congrFun hT' 1) 1
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  have h22 : e0 2 * e0 2 + e1 2 * e1 2 + e2 2 * e2 2 = 1 := by
    have := congrFun (congrFun hT' 2) 2
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  have h01 : e0 0 * e0 1 + e1 0 * e1 1 + e2 0 * e2 1 = 0 := by
    have := congrFun (congrFun hT' 0) 1
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  have h02 : e0 0 * e0 2 + e1 0 * e1 2 + e2 0 * e2 2 = 0 := by
    have := congrFun (congrFun hT' 0) 2
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  have h12 : e0 1 * e0 2 + e1 1 * e1 2 + e2 1 * e2 2 = 0 := by
    have := congrFun (congrFun hT' 1) 2
    simpa [triad, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] using this
  simp only [dot, Fin.sum_univ_three]
  linear_combination d 0 * d 0 * h00 + d 1 * d 1 * h11 + d 2 * d 2 * h22
    + 2 * d 0 * d 1 * h01 + 2 * d 0 * d 2 * h02 + 2 * d 1 * d 2 * h12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, ha0, A, hA, d, hd, h⟩
  have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  refine ⟨4 * α0 ^ 2 * A ^ 2, mul_pos (mul_pos (by norm_num) (pow_pos ha0 2)) hA2, ?_⟩
  intro e0 e1 e2 ht
  obtain ⟨u0, u1, u2, o01, o02, o12⟩ := ht
  have gap : ∀ n, IsUnit3 n → antipodalGap w n = 2 * α0 * A * dot n d := by
    intro n hn
    unfold antipodalGap
    rw [h n hn, h (-n) (unit_neg hn), dot_neg_left]
    ring
  rw [gap e0 u0, gap e1 u1, gap e2 u2]
  have hp := parseval3 e0 e1 e2 d ⟨u0, u1, u2, o01, o02, o12⟩
  rw [show dot d d = 1 from hd] at hp
  linear_combination (4 * α0 ^ 2 * A ^ 2) * hp

theorem std_triad : Triad ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [IsUnit3, dot, Fin.sum_univ_three]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨K, hK, hR⟩
  have := hR ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] std_triad
  norm_num [antipodalGap] at this
  linarith
