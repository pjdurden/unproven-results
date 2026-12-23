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
/-- The elementary charge has a unique strict maximum direction `p`, a unique strict
minimum at the antipode `-p`, and the antipodal sum of `e²` is the same on every axis. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ p → w.charge n < w.charge p) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ -p → w.charge (-p) < w.charge n) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge p ^ 2 + w.charge (-p) ^ 2)

-- @@ Proof
theorem wdot_neg_right (n d : Fin 3 → ℝ) : dot n (-d) = -dot n d := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem wdot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = -dot n d := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem unit3_neg {d : Fin 3 → ℝ} (hd : IsUnit3 d) : IsUnit3 (-d) := by
  unfold IsUnit3
  simp only [dot, Pi.neg_apply, neg_mul_neg]
  exact hd

theorem dot_lt_one {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d) (hne : n ≠ d) :
    dot n d < 1 := by
  unfold IsUnit3 dot at hn hd
  unfold dot
  rw [Fin.sum_univ_three] at hn hd ⊢
  by_contra hc
  push_neg at hc
  have s0 := sq_nonneg (n 0 - d 0)
  have s1 := sq_nonneg (n 1 - d 1)
  have s2 := sq_nonneg (n 2 - d 2)
  have e0 : (n 0 - d 0) ^ 2 = 0 := by nlinarith
  have e1 : (n 1 - d 1) ^ 2 = 0 := by nlinarith
  have e2 : (n 2 - d 2) ^ 2 = 0 := by nlinarith
  have h0 : n 0 = d 0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e0)
  have h1 : n 1 = d 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e1)
  have h2 : n 2 = d 2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e2)
  apply hne
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem neg_one_lt_dot {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d) (hne : n ≠ -d) :
    -1 < dot n d := by
  have := dot_lt_one hn (unit3_neg hd) hne
  rw [wdot_neg_right] at this
  linarith

theorem Kpos (w : World) : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

theorem charge_sq (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    w.charge n ^ 2 = 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n := by
  unfold World.charge
  exact Real.sq_sqrt (le_of_lt (mul_pos (Kpos w) (w.alpha_pos n hn)))

theorem charge_lt_of (w : World) {n m : Fin 3 → ℝ} (hn : IsUnit3 n) (hm : IsUnit3 m)
    (h : w.alpha n < w.alpha m) : w.charge n < w.charge m := by
  unfold World.charge
  have _hm := hm
  exact Real.sqrt_lt_sqrt (le_of_lt (mul_pos (Kpos w) (w.alpha_pos n hn)))
    (mul_lt_mul_of_pos_left h (Kpos w))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hdd : dot d d = 1 := hd
  have hs : ∀ n, IsUnit3 n → w.alpha n + w.alpha (-n) = 2 * α0 := by
    intro n hn
    rw [h n hn, h (-n) (unit3_neg hn), wdot_neg_left]
    ring
  have c3 : ∀ p, IsUnit3 p → ∀ n, IsUnit3 n →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge p ^ 2 + w.charge (-p) ^ 2 := by
    intro p hp n hn
    rw [charge_sq w hn, charge_sq w (unit3_neg hn), charge_sq w hp,
      charge_sq w (unit3_neg hp)]
    linear_combination (4 * Real.pi * w.eps0 * w.hbar * w.c) * (hs n hn - hs p hp)
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · refine ⟨-d, unit3_neg hd, ?_, ?_, c3 (-d) (unit3_neg hd)⟩
    · intro n hn hne
      apply charge_lt_of w hn (unit3_neg hd)
      rw [h n hn, h (-d) (unit3_neg hd), wdot_neg_left, hdd]
      have hx := neg_one_lt_dot hn hd hne
      nlinarith [mul_pos (mul_pos hα0 (neg_pos.mpr hneg)) (by linarith : (0:ℝ) < dot n d + 1)]
    · intro n hn hne
      rw [neg_neg] at hne ⊢
      apply charge_lt_of w hd hn
      rw [h d hd, h n hn, hdd]
      have hx := dot_lt_one hn hd hne
      nlinarith [mul_pos (mul_pos hα0 (neg_pos.mpr hneg)) (sub_pos.mpr hx)]
  · refine ⟨d, hd, ?_, ?_, c3 d hd⟩
    · intro n hn hne
      apply charge_lt_of w hn hd
      rw [h n hn, h d hd, hdd]
      have hx := dot_lt_one hn hd hne
      nlinarith [mul_pos (mul_pos hα0 hpos) (sub_pos.mpr hx)]
    · intro n hn hne
      apply charge_lt_of w (unit3_neg hd) hn
      rw [h (-d) (unit3_neg hd), h n hn, wdot_neg_left, hdd]
      have hx := neg_one_lt_dot hn hd hne
      nlinarith [mul_pos (mul_pos hα0 hpos) (by linarith : (0:ℝ) < dot n d + 1)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨p, hp, h1, -, -⟩
  have hne : -p ≠ p := by
    intro heq
    have h0 : ∀ i, p i = 0 := fun i => by
      have := congrFun heq i
      simp only [Pi.neg_apply] at this
      linarith
    have hp' := hp
    unfold IsUnit3 dot at hp'
    simp [h0] at hp'
  have := h1 (-p) (unit3_neg hp) hne
  change Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)) <
    Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)) at this
  exact lt_irrefl _ this
