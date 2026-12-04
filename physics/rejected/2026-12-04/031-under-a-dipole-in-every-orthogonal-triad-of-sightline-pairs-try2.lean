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
/-- Three sky directions forming an orthonormal triad. -/
def IsFrame (e1 e2 e3 : Fin 3 → ℝ) : Prop :=
  IsUnit3 e1 ∧ IsUnit3 e2 ∧ IsUnit3 e3 ∧ dot e1 e2 = 0 ∧ dot e1 e3 = 0 ∧ dot e2 e3 = 0

/-- Total antipodal anisotropy power seen by observing a triad of directions and
their opposites: the sum of squared differences α(e) - α(-e). -/
def dipolePower (w : World) (e1 e2 e3 : Fin 3 → ℝ) : ℝ :=
  (w.alpha e1 - w.alpha (-e1)) ^ 2 + (w.alpha e2 - w.alpha (-e2)) ^ 2 +
    (w.alpha e3 - w.alpha (-e3)) ^ 2

/-- The anisotropy power is the same for every orthonormal triad, and it is strictly
smaller than the squared antipodal sum α(n) + α(-n) along any sightline. -/
def Result (w : World) : Prop :=
  (∀ e1 e2 e3 f1 f2 f3 : Fin 3 → ℝ, IsFrame e1 e2 e3 → IsFrame f1 f2 f3 →
    dipolePower w e1 e2 e3 = dipolePower w f1 f2 f3) ∧
  (∀ e1 e2 e3 n : Fin 3 → ℝ, IsFrame e1 e2 e3 → IsUnit3 n →
    dipolePower w e1 e2 e3 < (w.alpha n + w.alpha (-n)) ^ 2)

-- @@ Proof
theorem dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem isUnit3_neg {x : Fin 3 → ℝ} (h : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 dot at *
  simp only [Pi.neg_apply, neg_mul_neg]
  exact h

theorem triad_complete (e1 e2 e3 d : Fin 3 → ℝ) (h1 : IsUnit3 e1) (h2 : IsUnit3 e2)
    (h3 : IsUnit3 e3) (h12 : dot e1 e2 = 0) (h13 : dot e1 e3 = 0) (h23 : dot e2 e3 = 0)
    (hd : IsUnit3 d) :
    dot e1 d ^ 2 + dot e2 d ^ 2 + dot e3 d ^ 2 = 1 := by
  simp only [IsUnit3, dot, Fin.sum_univ_three] at h1 h2 h3 h12 h13 h23 hd ⊢
  have hM : Matrix.of ![e1, e2, e3] * (Matrix.of ![e1, e2, e3]).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3
        | linear_combination h12
        | linear_combination h13
        | linear_combination h23
  have hM' : (Matrix.of ![e1, e2, e3]).transpose * Matrix.of ![e1, e2, e3] = 1 := by
    first
      | exact (letI := Matrix.invertibleOfRightInverse _ _ hM;
          invOf_mul_self (Matrix.of ![e1, e2, e3]))
      | exact mul_eq_one_comm.mp hM
      | exact Matrix.mul_eq_one_comm.mp hM
  have g : ∀ k l : Fin 3,
      e1 k * e1 l + e2 k * e2 l + e3 k * e3 l = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hM' k) l
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have g00 : e1 0 * e1 0 + e2 0 * e2 0 + e3 0 * e3 0 = 1 := by simpa using g 0 0
  have g11 : e1 1 * e1 1 + e2 1 * e2 1 + e3 1 * e3 1 = 1 := by simpa using g 1 1
  have g22 : e1 2 * e1 2 + e2 2 * e2 2 + e3 2 * e3 2 = 1 := by simpa using g 2 2
  have g01 : e1 0 * e1 1 + e2 0 * e2 1 + e3 0 * e3 1 = 0 := by simpa using g 0 1
  have g02 : e1 0 * e1 2 + e2 0 * e2 2 + e3 0 * e3 2 = 0 := by simpa using g 0 2
  have g12 : e1 1 * e1 2 + e2 1 * e2 2 + e3 1 * e3 2 = 0 := by simpa using g 1 2
  linear_combination d 0 ^ 2 * g00 + d 1 ^ 2 * g11 + d 2 ^ 2 * g22
    + 2 * d 0 * d 1 * g01 + 2 * d 0 * d 2 * g02 + 2 * d 1 * d 2 * g12 + hd

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a0, ha0, A, hA, d, hd, hα⟩
  have key : ∀ n, IsUnit3 n →
      w.alpha n - w.alpha (-n) = 2 * a0 * A * dot n d ∧
      w.alpha n + w.alpha (-n) = 2 * a0 := by
    intro n hn
    rw [hα n hn, hα (-n) (isUnit3_neg hn), dot_neg_left]
    constructor <;> ring
  have hAlt : A ^ 2 < 1 := by
    have p1 := w.alpha_pos d hd
    have p2 := w.alpha_pos (-d) (isUnit3_neg hd)
    rw [hα d hd, show dot d d = 1 from hd] at p1
    rw [hα (-d) (isUnit3_neg hd), dot_neg_left, show dot d d = 1 from hd] at p2
    have q1 : 0 < 1 + A := by nlinarith
    have q2 : 0 < 1 - A := by nlinarith
    nlinarith [mul_pos q1 q2]
  have power_eq : ∀ e1 e2 e3, IsFrame e1 e2 e3 →
      dipolePower w e1 e2 e3 = 4 * a0 ^ 2 * A ^ 2 := by
    rintro e1 e2 e3 ⟨h1, h2, h3, h12, h13, h23⟩
    unfold dipolePower
    rw [(key e1 h1).1, (key e2 h2).1, (key e3 h3).1]
    have hc := triad_complete e1 e2 e3 d h1 h2 h3 h12 h13 h23 hd
    linear_combination (4 * a0 ^ 2 * A ^ 2) * hc
  refine ⟨fun e1 e2 e3 f1 f2 f3 he hf => by rw [power_eq _ _ _ he, power_eq _ _ _ hf],
    fun e1 e2 e3 n he hn => ?_⟩
  rw [power_eq _ _ _ he, (key n hn).2]
  nlinarith [mul_pos (pow_pos ha0 2) (sub_pos.mpr hAlt)]

/-- A positive but non-dipolar α profile. -/
def expAlpha (n : Fin 3 → ℝ) : ℝ := Real.exp (n 0 + n 1 + n 2)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, expAlpha, fun _ _ => Real.exp_pos _⟩, ?_⟩
  rintro ⟨-, h⟩
  have hf : IsFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [IsUnit3, dot, Fin.sum_univ_three]
  have hn : IsUnit3 (![1, 0, 0] : Fin 3 → ℝ) := hf.1
  have h' := h ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ![1, 0, 0] hf hn
  change (expAlpha ![1, 0, 0] - expAlpha (-![1, 0, 0])) ^ 2
      + (expAlpha ![0, 1, 0] - expAlpha (-![0, 1, 0])) ^ 2
      + (expAlpha ![0, 0, 1] - expAlpha (-![0, 0, 1])) ^ 2
      < (expAlpha ![1, 0, 0] + expAlpha (-![1, 0, 0])) ^ 2 at h'
  have e1p : expAlpha ![1, 0, 0] = Real.exp 1 := by simp [expAlpha]
  have e1m : expAlpha (-![1, 0, 0]) = Real.exp (-1) := by simp [expAlpha]
  have e2p : expAlpha ![0, 1, 0] = Real.exp 1 := by simp [expAlpha]
  have e2m : expAlpha (-![0, 1, 0]) = Real.exp (-1) := by simp [expAlpha]
  have e3p : expAlpha ![0, 0, 1] = Real.exp 1 := by simp [expAlpha]
  have e3m : expAlpha (-![0, 0, 1]) = Real.exp (-1) := by simp [expAlpha]
  rw [e1p, e1m, e2p, e2m, e3p, e3m] at h'
  have hxy : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hx : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  nlinarith [Real.exp_pos (-1), sq_nonneg (Real.exp (-1)), mul_self_nonneg (Real.exp 1 - 2)]
