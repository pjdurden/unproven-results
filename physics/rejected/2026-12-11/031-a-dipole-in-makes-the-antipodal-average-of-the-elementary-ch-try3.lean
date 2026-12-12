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
/-- Every pair of opposite sightlines has the same quadratic-mean charge `E`, the
arithmetic mean of the pair never exceeds `E`, and along some sightline it is strictly
below `E`. -/
def Result (w : World) : Prop :=
  ∃ E : ℝ, 0 < E ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * E ^ 2) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n + w.charge (-n) ≤ 2 * E) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n + w.charge (-n) < 2 * E)

-- @@ Proof
theorem unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  have h' := hn
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

theorem dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

theorem alpha_arg_pos (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    0 < 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos)
    w.hbar_pos) w.c_pos) (w.alpha_pos n hn)

theorem charge_nonneg (w : World) (n : Fin 3 → ℝ) : 0 ≤ w.charge n := Real.sqrt_nonneg _

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨α0, hα0, A, hA, d, hd, hα⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 4 * Real.pi * w.eps0 * w.hbar * w.c := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos)
      w.hbar_pos) w.c_pos
  have hcsq : ∀ n, IsUnit3 n → w.charge n ^ 2 = K * w.alpha n := by
    intro n hn
    unfold World.charge
    rw [Real.sq_sqrt (le_of_lt (alpha_arg_pos w hn)), hKdef]
  have hsum : ∀ n, IsUnit3 n → w.alpha n + w.alpha (-n) = 2 * α0 := by
    intro n hn
    rw [hα n hn, hα (-n) (unit_neg hn), dot_neg_left]
    ring
  have hKa : 0 < K * α0 := mul_pos hK hα0
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.sqrt (K * α0) := ⟨_, rfl⟩
  have hE : 0 < E := by rw [hEdef]; exact Real.sqrt_pos.mpr hKa
  have hE2 : E ^ 2 = K * α0 := by rw [hEdef]; exact Real.sq_sqrt hKa.le
  have hpair : ∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * E ^ 2 := by
    intro n hn
    rw [hcsq n hn, hcsq (-n) (unit_neg hn), hE2]
    linear_combination K * hsum n hn
  refine ⟨E, hE, hpair, ?_, ?_⟩
  · intro n hn
    have h := hpair n hn
    have ha := charge_nonneg w n
    have hb := charge_nonneg w (-n)
    have hs : 0 ≤ w.charge n + w.charge (-n) + 2 * E := by linarith
    nlinarith [sq_nonneg (w.charge n - w.charge (-n)), hs]
  · refine ⟨d, hd, ?_⟩
    have hdd : dot d d = 1 := hd
    have ha2 : w.charge d ^ 2 = K * (α0 * (1 + A * 1)) := by
      rw [hcsq d hd, hα d hd, hdd]
    have hb2 : w.charge (-d) ^ 2 = K * (α0 * (1 + A * -1)) := by
      rw [hcsq (-d) (unit_neg hd), hα (-d) (unit_neg hd), dot_neg_left, hdd]
    have hne : w.charge d - w.charge (-d) ≠ 0 := by
      intro h0
      have hab : w.charge d = w.charge (-d) := by linarith
      have h' : w.charge d ^ 2 = w.charge (-d) ^ 2 := by rw [hab]
      rw [ha2, hb2] at h'
      have hm : (K * α0) * A = 0 := by linear_combination h' / 2
      rcases mul_eq_zero.mp hm with h3 | h3
      · linarith
      · exact hA h3
    have hsq : 0 < (w.charge d - w.charge (-d)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have h := hpair d hd
    have ha := charge_nonneg w d
    have hb := charge_nonneg w (-d)
    have hs : 0 ≤ w.charge d + w.charge (-d) + 2 * E := by linarith
    nlinarith [hsq, hs, h]

/-- A world with the same fine-structure constant in every direction. -/
def constWorld : World :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ), fun _ _ => by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨constWorld, ?_⟩
  rintro ⟨E, hE, h1, _, n, hn, hlt⟩
  have h := h1 n hn
  have hc : constWorld.charge (-n) = constWorld.charge n := rfl
  rw [hc] at h hlt
  have hs := charge_nonneg constWorld n
  nlinarith [hs, hE, hlt, h]
