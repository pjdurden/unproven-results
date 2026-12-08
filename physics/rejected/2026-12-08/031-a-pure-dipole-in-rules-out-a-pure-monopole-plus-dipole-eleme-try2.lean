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
/-- `f` is a monopole plus a dipole on the celestial sphere: on unit directions it
equals a constant plus a linear function of the direction (the dipole may be zero). -/
def MonoDipole (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ c0 : ℝ, ∃ D : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → f n = c0 + dot n D

/-- Result: α is a monopole plus a dipole, but the implied elementary charge is not
(so it carries higher multipoles and in particular is not constant). -/
def Result (w : World) : Prop :=
  MonoDipole w.alpha ∧ ¬ MonoDipole w.charge

-- @@ Proof
theorem K_pos (w : World) : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

theorem charge_sq (w : World) (n : Fin 3 → ℝ) (hn : IsUnit3 n) :
    w.charge n ^ 2 = 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n := by
  unfold World.charge
  rw [Real.sq_sqrt (mul_pos (K_pos w) (w.alpha_pos n hn)).le]

theorem dot_neg_left (n D : Fin 3 → ℝ) : dot (-n) D = - dot n D := by
  simp only [dot, Fin.sum_univ_three, Pi.neg_apply]
  ring

theorem isUnit3_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 at hn ⊢
  rw [show dot (-n) (-n) = dot n n by
    simp only [dot, Fin.sum_univ_three, Pi.neg_apply]; ring]
  exact hn

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hH
  unfold Result
  refine ⟨?_, ?_⟩
  · unfold MonoDipole
    refine ⟨α0, fun i => α0 * A * d i, fun n hn => ?_⟩
    rw [h n hn]
    simp only [dot, Fin.sum_univ_three]
    ring
  · unfold MonoDipole
    intro hm
    obtain ⟨e0, D, hD⟩ := hm
    obtain ⟨K, hK, hKeq⟩ : ∃ K : ℝ, 0 < K ∧
        ∀ n, IsUnit3 n → w.charge n ^ 2 = K * w.alpha n :=
      ⟨_, K_pos w, fun n hn => charge_sq w n hn⟩
    have key : ∀ n, IsUnit3 n → (e0 + dot n D) ^ 2 = K * (α0 * (1 + A * dot n d)) := by
      intro n hn
      rw [← hD n hn, ← h n hn]
      exact hKeq n hn
    have sumrel : ∀ n, IsUnit3 n → (dot n D) ^ 2 = K * α0 - e0 ^ 2 := by
      intro n hn
      have h1 := key n hn
      have h2 := key (-n) (isUnit3_neg hn)
      simp only [dot_neg_left] at h2
      linear_combination (h1 + h2) / 2
    have e1 : IsUnit3 ![(1 : ℝ), 0, 0] := by norm_num [IsUnit3, dot, Fin.sum_univ_three]
    have e2 : IsUnit3 ![(0 : ℝ), 1, 0] := by norm_num [IsUnit3, dot, Fin.sum_univ_three]
    have e3 : IsUnit3 ![(3 / 5 : ℝ), 4 / 5, 0] := by
      norm_num [IsUnit3, dot, Fin.sum_univ_three]
    have c1 : dot ![(1 : ℝ), 0, 0] D = D 0 := by
      simp [dot, Fin.sum_univ_three]
    have c2 : dot ![(0 : ℝ), 1, 0] D = D 1 := by
      simp [dot, Fin.sum_univ_three]
    have c3 : dot ![(3 / 5 : ℝ), 4 / 5, 0] D = 3 / 5 * D 0 + 4 / 5 * D 1 := by
      simp [dot, Fin.sum_univ_three] <;> ring
    have r1 := sumrel _ e1
    have r2 := sumrel _ e2
    have r3 := sumrel _ e3
    rw [c1] at r1
    rw [c2] at r2
    rw [c3] at r3
    have hprod : D 0 * D 1 = 0 := by
      linear_combination (25 / 24) * (r3 - (9 / 25) * r1 - (16 / 25) * r2)
    have hcsq : (K * α0 - e0 ^ 2) ^ 2 = 0 := by
      linear_combination (-(K * α0 - e0 ^ 2)) * r2 - (D 1) ^ 2 * r1 + (D 0 * D 1) * hprod
    have hc : K * α0 - e0 ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hcsq
    have rd := sumrel d hd
    rw [hc] at rd
    have hx : dot d D = 0 := (pow_eq_zero_iff two_ne_zero).mp rd
    have hdd : dot d d = 1 := hd
    have k1 := key d hd
    have k2 := key (-d) (isUnit3_neg hd)
    simp only [dot_neg_left] at k2
    rw [hx, hdd] at k1 k2
    have hz : K * α0 * A = 0 := by linear_combination (k2 - k1) / 2
    exact mul_ne_zero (mul_ne_zero hK.ne' hα0.ne') hA hz

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨_, hno⟩ := hR
  apply hno
  unfold MonoDipole
  refine ⟨Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)), 0, fun n _ => ?_⟩
  show Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137))
      = Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)) + dot n 0
  rw [show dot n 0 = 0 by simp [dot], add_zero]
