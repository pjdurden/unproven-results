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
/-- Rydberg (atomic binding) energy per unit electron mass implied in direction `n`,
R = e⁴ / (32 π² ε₀² ħ²), using the direction-dependent elementary charge. -/
def bindingScale (w : World) (n : Fin 3 → ℝ) : ℝ :=
  w.charge n ^ 4 / (32 * Real.pi ^ 2 * w.eps0 ^ 2 * w.hbar ^ 2)

/-- The antipodal average of the atomic binding scale is not the same along every axis. -/
def Result (w : World) : Prop :=
  ∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧
    bindingScale w n + bindingScale w (-n) ≠ bindingScale w m + bindingScale w (-m)

-- @@ Proof
lemma unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 dot at *
  simpa [Pi.neg_apply, neg_mul_neg] using hn

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma binding_eq (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    bindingScale w n = w.c ^ 2 * w.alpha n ^ 2 / 2 := by
  have hK : 0 ≤ 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n := by
    have h1 := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) Real.pi_pos)
      w.eps0_pos) w.hbar_pos) w.c_pos
    exact (mul_pos h1 (w.alpha_pos n hn)).le
  have hsq : w.charge n ^ 2 = 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n :=
    Real.sq_sqrt hK
  have h4 : w.charge n ^ 4 = (4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n) ^ 2 := by
    rw [← hsq]; ring
  have hπ := Real.pi_pos.ne'
  have he := w.eps0_pos.ne'
  have hh := w.hbar_pos.ne'
  have hD : (32 * Real.pi ^ 2 * w.eps0 ^ 2 * w.hbar ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))
      (pow_ne_zero 2 he)) (pow_ne_zero 2 hh)
  rw [bindingScale, h4, div_eq_iff hD]
  ring

lemma key (w : World) (α0 A : ℝ) (hα0 : 0 < α0) (hA : A ≠ 0) (d : Fin 3 → ℝ)
    (hd : IsUnit3 d)
    (h : ∀ n : Fin 3 → ℝ, IsUnit3 n → w.alpha n = α0 * (1 + A * dot n d))
    (m : Fin 3 → ℝ) (hm : IsUnit3 m) (hx : dot m d * dot m d ≠ 1) : Result w := by
  refine ⟨d, m, hd, hm, ?_⟩
  intro heq
  rw [binding_eq w hd, binding_eq w (unit_neg hd), binding_eq w hm,
    binding_eq w (unit_neg hm), h d hd, h (-d) (unit_neg hd), h m hm,
    h (-m) (unit_neg hm), dot_neg_left, dot_neg_left,
    show dot d d = 1 from hd] at heq
  have h0 : (w.c ^ 2 * α0 ^ 2 * A ^ 2) * (1 - dot m d * dot m d) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 w.c_pos.ne') (pow_ne_zero 2 hα0.ne'))
      (pow_ne_zero 2 hA)) h1
  · exact hx (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hdd := hd
  unfold IsUnit3 dot at hdd
  rw [Fin.sum_univ_three] at hdd
  by_cases h0 : d 0 * d 0 = 1
  · by_cases h1 : d 1 * d 1 = 1
    · have e : dot ![0, 0, 1] d = d 2 := by simp [dot, Fin.sum_univ_three]
      refine key w α0 A hα0 hA d hd h ![0, 0, 1]
        (by simp [IsUnit3, dot, Fin.sum_univ_three]) ?_
      rw [e]
      intro h2
      linarith
    · have e : dot ![0, 1, 0] d = d 1 := by simp [dot, Fin.sum_univ_three]
      refine key w α0 A hα0 hA d hd h ![0, 1, 0]
        (by simp [IsUnit3, dot, Fin.sum_univ_three]) ?_
      rw [e]
      exact h1
  · have e : dot ![1, 0, 0] d = d 0 := by simp [dot, Fin.sum_univ_three]
    refine key w α0 A hα0 hA d hd h ![1, 0, 0]
      (by simp [IsUnit3, dot, Fin.sum_univ_three]) ?_
    rw [e]
    exact h0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨n, m, _, _, h⟩
  apply h
  simp only [bindingScale, World.charge]
