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
/-- In this world, the inferred elementary charge varies across the sky, but the sum
of its squares over any pair of opposite directions is the same for every pair. -/
def Result (w : World) : Prop :=
  (∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧ w.charge n ≠ w.charge m) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2)

-- @@ Proof
lemma neg_unit (n : Fin 3 → ℝ) (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 dot at hn ⊢
  rw [Fin.sum_univ_three] at hn ⊢
  simp only [Pi.neg_apply]
  linear_combination hn

lemma dot_neg (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma charge_sq (w : World) (n : Fin 3 → ℝ) (hn : IsUnit3 n) :
    w.charge n ^ 2 = 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n := by
  unfold World.charge
  have h : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      w.eps0_pos) w.hbar_pos) w.c_pos) (w.alpha_pos n hn)
  rw [Real.sq_sqrt h.le]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  constructor
  · refine ⟨d, -d, hd, neg_unit d hd, ?_⟩
    intro heq
    have e1 := charge_sq w d hd
    have e2 := charge_sq w (-d) (neg_unit d hd)
    rw [heq] at e1
    rw [h d hd, show dot d d = 1 from hd] at e1
    rw [h (-d) (neg_unit d hd), dot_neg, show dot d d = 1 from hd] at e2
    have hK : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        w.eps0_pos) w.hbar_pos) w.c_pos
    have hm : (4 * Real.pi * w.eps0 * w.hbar * w.c) * α0 * A = 0 := by
      linear_combination (e2 - e1) / 2
    rcases mul_eq_zero.mp hm with h3 | h3
    · exact (mul_pos hK hα0).ne' h3
    · exact hA h3
  · intro n m hn hm
    rw [charge_sq w n hn, charge_sq w (-n) (neg_unit n hn),
      charge_sq w m hm, charge_sq w (-m) (neg_unit m hm),
      h n hn, h (-n) (neg_unit n hn), h m hm, h (-m) (neg_unit m hm),
      dot_neg, dot_neg]
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨⟨n, m, _, _, hne⟩, _⟩
  exact hne rfl
