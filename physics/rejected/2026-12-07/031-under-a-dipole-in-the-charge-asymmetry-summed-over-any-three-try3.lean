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
/-- An orthonormal frame of three sky directions. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Antipodal asymmetry of the squared elementary charge seen in direction `n`. -/
def chargeAsym (w : World) (n : Fin 3 → ℝ) : ℝ :=
  (w.charge n ^ 2 - w.charge (-n) ^ 2) / (w.charge n ^ 2 + w.charge (-n) ^ 2)

/-- Some positive number equals the total squared charge asymmetry along every orthonormal
frame of sky directions. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → ∑ i, chargeAsym w (e i) ^ 2 = K

-- @@ Proof
def kap (w : World) : ℝ := 4 * Real.pi * w.eps0 * w.hbar * w.c

lemma kap_pos (w : World) : 0 < kap w :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

lemma unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3
  rw [show dot (-n) (-n) = dot n n by simp [dot]]
  exact hn

lemma dot_neg (n d : Fin 3 → ℝ) : dot (-n) d = -dot n d := by
  simp [dot, neg_mul, Finset.sum_neg_distrib]

lemma charge_sq (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    w.charge n ^ 2 = kap w * w.alpha n := by
  show Real.sqrt (kap w * w.alpha n) ^ 2 = kap w * w.alpha n
  exact Real.sq_sqrt (mul_pos (kap_pos w) (w.alpha_pos n hn)).le

lemma asym_eq (w : World) {α0 A : ℝ} {d : Fin 3 → ℝ} (hα0 : 0 < α0)
    (h : ∀ n : Fin 3 → ℝ, IsUnit3 n → w.alpha n = α0 * (1 + A * dot n d))
    {n : Fin 3 → ℝ} (hn : IsUnit3 n) : chargeAsym w n = A * dot n d := by
  have hn' := unit_neg hn
  unfold chargeAsym
  rw [charge_sq w hn, charge_sq w hn', h n hn, h (-n) hn', dot_neg]
  have hk := kap_pos w
  have hden : kap w * (α0 * (1 + A * dot n d)) + kap w * (α0 * (1 + A * -dot n d))
      = 2 * kap w * α0 := by ring
  rw [hden, div_eq_iff (mul_pos (mul_pos two_pos hk) hα0).ne']
  ring

lemma parseval (e : Fin 3 → Fin 3 → ℝ) (he : IsFrame e) (d : Fin 3 → ℝ) :
    ∑ i, dot (e i) d ^ 2 = dot d d := by
  have h1 : Matrix.of e * (Matrix.of e).transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact he i j
  have h2 : (Matrix.of e).transpose * Matrix.of e = 1 := by
    first
      | (letI := Matrix.invertibleOfRightInverse _ _ h1
         exact invOf_mul_self (Matrix.of e))
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.mp h1
  have g : ∀ j k, ∑ i, e i j * e i k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun h2 j) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply] using this
  have g00 := g 0 0
  have g11 := g 1 1
  have g22 := g 2 2
  have g01 := g 0 1
  have g02 := g 0 2
  have g12 := g 1 2
  simp [Fin.sum_univ_three] at g00 g11 g22 g01 g02 g12
  simp only [dot, Fin.sum_univ_three]
  linear_combination (d 0) ^ 2 * g00 + (d 1) ^ 2 * g11 + (d 2) ^ 2 * g22
    + 2 * d 0 * d 1 * g01 + 2 * d 0 * d 2 * g02 + 2 * d 1 * d 2 * g12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨α0, hα0, A, hA, d, hd, h⟩
  refine ⟨A ^ 2, lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA)), ?_⟩
  intro e he
  have hu : ∀ i, IsUnit3 (e i) := fun i => by
    show dot (e i) (e i) = 1
    simpa using he i i
  have hs : ∀ i, chargeAsym w (e i) = A * dot (e i) d := fun i => asym_eq w hα0 h (hu i)
  simp only [hs]
  have hp := parseval e he d
  rw [show dot d d = 1 from hd] at hp
  rw [Fin.sum_univ_three] at hp ⊢
  linear_combination A ^ 2 * hp

def constWorld : World :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ), fun _ _ => by norm_num⟩

def stdFrame : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0

lemma stdFrame_isFrame : IsFrame stdFrame := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stdFrame, dot]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨constWorld, ?_⟩
  rintro ⟨K, hK, hall⟩
  have hsum := hall stdFrame stdFrame_isFrame
  have z : ∀ i, chargeAsym constWorld (stdFrame i) = 0 := by
    intro i
    simp [chargeAsym, World.charge, constWorld]
  simp [z] at hsum
  linarith
