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
/-- An orthonormal frame of three sky axes. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Sum over the three axes of the squared antipodal difference of α. -/
def antipodalPower (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Every orthogonal six-sightline survey sees the same strictly positive antipodal
power P, and P is below the square of every antipodal sum of α. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ (∀ e, IsFrame e → antipodalPower w e = P) ∧
    ∀ n : Fin 3 → ℝ, IsUnit3 n → P < (w.alpha n + w.alpha (-n)) ^ 2

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  unfold dot
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma neg_unit {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 at *
  rw [dot_neg_left]
  unfold dot at *
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  exact hx

lemma frame_sum (e : Fin 3 → Fin 3 → ℝ) (he : IsFrame e) (d : Fin 3 → ℝ) :
    ∑ i, dot (e i) d ^ 2 = dot d d := by
  have h1 : Matrix.of e * Matrix.transpose (Matrix.of e) = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Matrix.one_apply, ← he i j]
    rfl
  have h2 : Matrix.transpose (Matrix.of e) * Matrix.of e = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.mp h1
      | (rw [← Matrix.inv_eq_right_inv h1]
         exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h1))
  have key : ∀ j k, ∑ i, e i j * e i k = (1 : Matrix (Fin 3) (Fin 3) ℝ) j k := by
    intro j k
    rw [← h2, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  have k00 := key 0 0
  have k11 := key 1 1
  have k22 := key 2 2
  have k01 := key 0 1
  have k02 := key 0 2
  have k12 := key 1 2
  rw [Fin.sum_univ_three, Matrix.one_apply_eq] at k00 k11 k22
  rw [Fin.sum_univ_three, Matrix.one_apply_ne (by decide)] at k01 k02 k12
  unfold dot
  simp only [Fin.sum_univ_three]
  linear_combination d 0 * d 0 * k00 + d 1 * d 1 * k11 + d 2 * d 2 * k22
    + 2 * d 0 * d 1 * k01 + 2 * d 0 * d 2 * k02 + 2 * d 1 * d 2 * k12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hdd : dot d d = 1 := hd
  have hA2 : A ^ 2 < 1 := by
    have p1 := w.alpha_pos d hd
    have p2 := w.alpha_pos (-d) (neg_unit hd)
    rw [h d hd, hdd] at p1
    rw [h (-d) (neg_unit hd), dot_neg_left, hdd] at p2
    have q1 : 0 < 1 + A := by
      by_contra hc
      have hc' : 1 + A ≤ 0 := not_lt.mp hc
      nlinarith
    have q2 : 0 < 1 - A := by
      by_contra hc
      have hc' : 1 - A ≤ 0 := not_lt.mp hc
      nlinarith
    nlinarith
  have hApos : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  refine ⟨4 * α0 ^ 2 * A ^ 2, by positivity, ?_, ?_⟩
  · intro e he
    have hu : ∀ i, IsUnit3 (e i) := by
      intro i
      have := he i i
      simp only [eq_self_iff_true, ite_true] at this
      exact this
    have step : ∀ i, w.alpha (e i) - w.alpha (-(e i)) = 2 * α0 * A * dot (e i) d := by
      intro i
      rw [h _ (hu i), h _ (neg_unit (hu i)), dot_neg_left]
      ring
    have hf := frame_sum e he d
    rw [Fin.sum_univ_three] at hf
    unfold antipodalPower
    rw [Fin.sum_univ_three, step 0, step 1, step 2]
    linear_combination (4 * α0 ^ 2 * A ^ 2) * hf + (4 * α0 ^ 2 * A ^ 2) * hdd
  · intro n hn
    rw [h n hn, h (-n) (neg_unit hn), dot_neg_left]
    have e1 : α0 * (1 + A * dot n d) + α0 * (1 + A * -dot n d) = 2 * α0 := by ring
    rw [e1]
    have := mul_lt_mul_of_pos_left hA2 (pow_pos hα0 2)
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨P, hP, hfr, -⟩
  have hE : IsFrame (fun i j => if i = j then (1 : ℝ) else 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, Fin.sum_univ_three]
  have := hfr _ hE
  simp [antipodalPower] at this
  linarith
