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
/-- The elementary charge inferred across the sky is not a monopole plus a dipole:
no constant e₀ and vector b give e(n) = e₀ + n · b on every unit direction. -/
def Result (w : World) : Prop :=
  ¬ ∃ e0 : ℝ, ∃ b : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n = e0 + dot n b

-- @@ Proof
theorem dot_neg_left (n b : Fin 3 → ℝ) : dot (-n) b = - dot n b := by
  unfold dot
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem isUnit3_neg {n : Fin 3 → ℝ} (h : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 at h ⊢
  unfold dot at h ⊢
  simp only [Pi.neg_apply, neg_mul_neg]
  exact h

theorem charge_sq (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    w.charge n ^ 2 = (4 * Real.pi * w.eps0 * w.hbar * w.c) * w.alpha n := by
  have hK : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) Real.pi_pos)
      w.eps0_pos) w.hbar_pos) w.c_pos
  unfold World.charge
  rw [Real.sq_sqrt]
  exact (mul_pos hK (w.alpha_pos n hn)).le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hH
  unfold Result
  rintro ⟨e0, b, hb⟩
  have hK0 : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) Real.pi_pos)
      w.eps0_pos) w.hbar_pos) w.c_pos
  have key0 : ∀ n, IsUnit3 n →
      (e0 + dot n b) ^ 2 = (4 * Real.pi * w.eps0 * w.hbar * w.c) * (α0 * (1 + A * dot n d)) := by
    intro n hn
    rw [← hb n hn, ← h n hn]
    exact charge_sq w hn
  obtain ⟨K, hK, key⟩ : ∃ K : ℝ, 0 < K ∧ ∀ n, IsUnit3 n →
      (e0 + dot n b) ^ 2 = K * (α0 * (1 + A * dot n d)) := ⟨_, hK0, key0⟩
  have sumEq : ∀ n, IsUnit3 n → (dot n b) ^ 2 = K * α0 - e0 ^ 2 := by
    intro n hn
    have h1 := key n hn
    have h2 := key (-n) (isUnit3_neg hn)
    rw [dot_neg_left, dot_neg_left] at h2
    linear_combination (h1 + h2) / 2
  have difEq : ∀ n, IsUnit3 n → 2 * e0 * dot n b = K * α0 * A * dot n d := by
    intro n hn
    have h1 := key n hn
    have h2 := key (-n) (isUnit3_neg hn)
    rw [dot_neg_left, dot_neg_left] at h2
    linear_combination (h1 - h2) / 2
  have hu1 : IsUnit3 (![1, 0, 0] : Fin 3 → ℝ) := by
    norm_num [IsUnit3, dot, Fin.sum_univ_three]
  have hu2 : IsUnit3 (![0, 1, 0] : Fin 3 → ℝ) := by
    norm_num [IsUnit3, dot, Fin.sum_univ_three]
  have hu3 : IsUnit3 (![3 / 5, 4 / 5, 0] : Fin 3 → ℝ) := by
    norm_num [IsUnit3, dot, Fin.sum_univ_three]
  have hd1 : dot (![1, 0, 0] : Fin 3 → ℝ) b = b 0 := by
    simp [dot, Fin.sum_univ_three]
  have hd2 : dot (![0, 1, 0] : Fin 3 → ℝ) b = b 1 := by
    simp [dot, Fin.sum_univ_three]
  have hd3 : dot (![3 / 5, 4 / 5, 0] : Fin 3 → ℝ) b = 3 / 5 * b 0 + 4 / 5 * b 1 := by
    simp [dot, Fin.sum_univ_three] <;> ring
  have s1 := sumEq _ hu1
  have s2 := sumEq _ hu2
  have s3 := sumEq _ hu3
  rw [hd1] at s1
  rw [hd2] at s2
  rw [hd3] at s3
  have hbb : b 0 * b 1 = 0 := by
    linear_combination (25 / 24) * s3 - (9 / 24) * s1 - (16 / 24) * s2
  have hc2 : (K * α0 - e0 ^ 2) ^ 2 = 0 := by
    linear_combination (-(K * α0 - e0 ^ 2)) * s1 - (b 0) ^ 2 * s2 + (b 0 * b 1) * hbb
  have hc : K * α0 - e0 ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hc2
  have hdb : dot d b = 0 := by
    have hs := sumEq d hd
    rw [hc] at hs
    exact (pow_eq_zero_iff two_ne_zero).mp hs
  have hdd : dot d d = 1 := hd
  have hdif := difEq d hd
  rw [hdb, hdd] at hdif
  have hne : K * α0 * A ≠ 0 := mul_ne_zero (mul_ne_zero hK.ne' hα0.ne') hA
  apply hne
  linear_combination -hdif

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  intro hR
  apply hR
  refine ⟨Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)), 0, ?_⟩
  intro n _
  show Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137))
    = Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)) + dot n 0
  simp [dot]
