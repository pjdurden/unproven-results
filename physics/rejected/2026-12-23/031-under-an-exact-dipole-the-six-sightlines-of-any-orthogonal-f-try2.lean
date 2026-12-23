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
/-- Antipodal asymmetry of α along the axis through `n`. -/
def asym (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Three mutually orthogonal unit sightlines. -/
def Orthonormal3 (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- There is a positive anisotropy budget P: every orthogonal triad of sightlines
measures exactly P in summed squared antipodal asymmetry, no single axis exceeds P,
and some axis attains it. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧
    (∀ e : Fin 3 → Fin 3 → ℝ, Orthonormal3 e → ∑ i, asym w (e i) ^ 2 = P) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → asym w n ^ 2 ≤ P) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ asym w n ^ 2 = P)

-- @@ Proof
lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  simp only [dot, Pi.neg_apply, Fin.sum_univ_three]
  ring

lemma unit_neg (n : Fin 3 → ℝ) (hn : IsUnit3 n) : IsUnit3 (-n) := by
  simp only [IsUnit3, dot, Pi.neg_apply, Fin.sum_univ_three] at hn ⊢
  linear_combination hn

lemma cs (n d : Fin 3 → ℝ) (hn : IsUnit3 n) (hd : IsUnit3 d) : dot n d ^ 2 ≤ 1 := by
  simp only [IsUnit3, dot, Fin.sum_univ_three] at hn hd ⊢
  have key : (n 0 * d 0 + n 1 * d 1 + n 2 * d 2) ^ 2
      + (n 0 * d 1 - n 1 * d 0) ^ 2 + (n 0 * d 2 - n 2 * d 0) ^ 2
      + (n 1 * d 2 - n 2 * d 1) ^ 2 = 1 := by
    linear_combination (d 0 * d 0 + d 1 * d 1 + d 2 * d 2) * hn + hd
  nlinarith [key, sq_nonneg (n 0 * d 1 - n 1 * d 0), sq_nonneg (n 0 * d 2 - n 2 * d 0),
    sq_nonneg (n 1 * d 2 - n 2 * d 1)]

lemma transpose_mul_self_eq_one (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hMM : M * Matrix.transpose M = 1) : Matrix.transpose M * M = 1 := by
  first
  | exact Matrix.mul_eq_one_comm.mp hMM
  | exact mul_eq_one_comm.mp hMM
  | (have hdet : IsUnit M.det := by
       have h1 := congrArg Matrix.det hMM
       rw [Matrix.det_mul, Matrix.det_one] at h1
       exact isUnit_of_mul_eq_one _ _ h1
     have hinv : M⁻¹ = Matrix.transpose M := Matrix.inv_eq_right_inv hMM
     rw [← hinv]
     exact Matrix.nonsing_inv_mul M hdet)

lemma frame_sum (e : Fin 3 → Fin 3 → ℝ) (horth : Orthonormal3 e) (d : Fin 3 → ℝ) :
    ∑ i, dot (e i) d ^ 2 = dot d d := by
  have hMM : (Matrix.of e) * Matrix.transpose (Matrix.of e) = 1 := by
    ext i j
    have := horth i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.of_apply, dot] using this
  have hT : Matrix.transpose (Matrix.of e) * (Matrix.of e) = 1 :=
    transpose_mul_self_eq_one _ hMM
  have key : ∀ j k, ∑ i, e i j * e i k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun hT j) k
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.of_apply] using this
  have h00 : e 0 0 * e 0 0 + e 1 0 * e 1 0 + e 2 0 * e 2 0 = 1 := by
    have := key 0 0
    rw [if_pos rfl] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  have h11 : e 0 1 * e 0 1 + e 1 1 * e 1 1 + e 2 1 * e 2 1 = 1 := by
    have := key 1 1
    rw [if_pos rfl] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  have h22 : e 0 2 * e 0 2 + e 1 2 * e 1 2 + e 2 2 * e 2 2 = 1 := by
    have := key 2 2
    rw [if_pos rfl] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  have h01 : e 0 0 * e 0 1 + e 1 0 * e 1 1 + e 2 0 * e 2 1 = 0 := by
    have := key 0 1
    rw [if_neg (show (0 : Fin 3) ≠ 1 by decide)] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  have h02 : e 0 0 * e 0 2 + e 1 0 * e 1 2 + e 2 0 * e 2 2 = 0 := by
    have := key 0 2
    rw [if_neg (show (0 : Fin 3) ≠ 2 by decide)] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  have h12 : e 0 1 * e 0 2 + e 1 1 * e 1 2 + e 2 1 * e 2 2 = 0 := by
    have := key 1 2
    rw [if_neg (show (1 : Fin 3) ≠ 2 by decide)] at this
    simp only [Fin.sum_univ_three] at this
    linear_combination this
  simp only [dot, Fin.sum_univ_three]
  linear_combination (d 0 * d 0) * h00 + (d 1 * d 1) * h11 + (d 2 * d 2) * h22
    + (2 * d 0 * d 1) * h01 + (2 * d 0 * d 2) * h02 + (2 * d 1 * d 2) * h12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hdiff : ∀ n, IsUnit3 n → asym w n = 2 * α0 * A * dot n d := by
    intro n hn
    unfold asym
    rw [h n hn, h (-n) (unit_neg n hn), dot_neg_left]
    ring
  have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
  have hα2 : 0 < α0 ^ 2 := by positivity
  have hP : 0 < 4 * α0 ^ 2 * A ^ 2 := mul_pos (mul_pos (by norm_num) hα2) hA2
  refine ⟨4 * α0 ^ 2 * A ^ 2, hP, ?_, ?_, ?_⟩
  · intro e horth
    have hu : ∀ i, IsUnit3 (e i) := by
      intro i
      have := horth i i
      rw [if_pos rfl] at this
      exact this
    have hsq : ∀ i, asym w (e i) ^ 2 = 4 * α0 ^ 2 * A ^ 2 * dot (e i) d ^ 2 := by
      intro i
      rw [hdiff (e i) (hu i)]
      ring
    simp_rw [hsq]
    rw [← Finset.mul_sum, frame_sum e horth d, show dot d d = 1 from hd, mul_one]
  · intro n hn
    rw [hdiff n hn]
    have hc := cs n d hn hd
    have hrw : (2 * α0 * A * dot n d) ^ 2 = 4 * α0 ^ 2 * A ^ 2 * dot n d ^ 2 := by ring
    rw [hrw]
    calc 4 * α0 ^ 2 * A ^ 2 * dot n d ^ 2 ≤ 4 * α0 ^ 2 * A ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hc hP.le
      _ = 4 * α0 ^ 2 * A ^ 2 := mul_one _
  · refine ⟨d, hd, ?_⟩
    rw [hdiff d hd, show dot d d = 1 from hd]
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨P, hP, -, -, n, -, hEq⟩
  change ((1 / 137 : ℝ) - 1 / 137) ^ 2 = P at hEq
  have h0 : P = 0 := by
    rw [← hEq]
    ring
  linarith
