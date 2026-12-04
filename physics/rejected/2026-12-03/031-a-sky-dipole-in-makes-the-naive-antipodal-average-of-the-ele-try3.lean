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
/-- Opposite-direction charge structure: the antipodal sum of e² is a fixed 2E², the
antipodal mean of e never exceeds E, and along some axis it falls strictly below E. -/
def Result (w : World) : Prop :=
  ∃ E : ℝ, 0 < E ∧
    (∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * E ^ 2) ∧
    (∀ n, IsUnit3 n → w.charge n + w.charge (-n) ≤ 2 * E) ∧
    (∃ m, IsUnit3 m ∧ w.charge m + w.charge (-m) < 2 * E)

-- @@ Proof
lemma neg_unit3 {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 dot at hn ⊢
  rw [Fin.sum_univ_three] at hn ⊢
  simp only [Pi.neg_apply]
  linear_combination hn

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = -dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma K_pos (w : World) : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

lemma charge_sq (w : World) (n : Fin 3 → ℝ) (hn : 0 ≤ w.alpha n) :
    w.charge n ^ 2 = (4 * Real.pi * w.eps0 * w.hbar * w.c) * w.alpha n := by
  unfold World.charge
  rw [Real.sq_sqrt (mul_nonneg (K_pos w).le hn)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, h0, A, hA, d, hd, h⟩
  have hK := K_pos w
  have hKa : 0 < (4 * Real.pi * w.eps0 * w.hbar * w.c) * α0 := mul_pos hK h0
  have key : ∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2
      = 2 * Real.sqrt ((4 * Real.pi * w.eps0 * w.hbar * w.c) * α0) ^ 2 := by
    intro n hn
    have hn' := neg_unit3 hn
    rw [charge_sq w n (w.alpha_pos n hn).le, charge_sq w (-n) (w.alpha_pos (-n) hn').le,
      Real.sq_sqrt hKa.le, h n hn, h (-n) hn', dot_neg_left]
    ring
  have hE := Real.sqrt_pos.mpr hKa
  refine ⟨_, hE, key, ?_, ?_⟩
  · intro n hn
    have k := key n hn
    have ha : 0 ≤ w.charge n := Real.sqrt_nonneg _
    have hb : 0 ≤ w.charge (-n) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (w.charge n - w.charge (-n))]
  · refine ⟨d, hd, ?_⟩
    have hd' := neg_unit3 hd
    have ha : 0 ≤ w.charge d := Real.sqrt_nonneg _
    have hb : 0 ≤ w.charge (-d) := Real.sqrt_nonneg _
    have k := key d hd
    have hsq : w.charge d ^ 2 - w.charge (-d) ^ 2
        = 2 * ((4 * Real.pi * w.eps0 * w.hbar * w.c) * α0) * A := by
      rw [charge_sq w d (w.alpha_pos d hd).le, charge_sq w (-d) (w.alpha_pos (-d) hd').le,
        h d hd, h (-d) hd', dot_neg_left, show dot d d = 1 from hd]
      ring
    have hne : w.charge d - w.charge (-d) ≠ 0 := by
      intro e
      have he : w.charge d = w.charge (-d) := sub_eq_zero.mp e
      rw [he, sub_self] at hsq
      have hnz : 2 * ((4 * Real.pi * w.eps0 * w.hbar * w.c) * α0) * A ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hKa.ne') hA
      exact hnz hsq.symm
    have hp : 0 < (w.charge d - w.charge (-d)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨E, hE, h1, _, m, hm, hlt⟩
  have k := h1 m hm
  change Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137 : ℝ)) ^ 2
      + Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137 : ℝ)) ^ 2 = 2 * E ^ 2 at k
  change Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137 : ℝ))
      + Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137 : ℝ)) < 2 * E at hlt
  have hs := Real.sqrt_nonneg (4 * Real.pi * 1 * 1 * 1 * (1 / 137 : ℝ))
  nlinarith
