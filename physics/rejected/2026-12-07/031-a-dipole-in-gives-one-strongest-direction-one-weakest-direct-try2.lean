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
/-- There is a unique sky direction `p` of maximal fine-structure constant, the minimum
is attained uniquely at the antipode `-p`, and every direction at 90° from `p` sees
exactly the mean of the two extremes. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ p → w.alpha n < w.alpha p) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ -p → w.alpha (-p) < w.alpha n) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → dot n p = 0 → 2 * w.alpha n = w.alpha p + w.alpha (-p))

-- @@ Proof
lemma dot3_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  simp only [dot, Fin.sum_univ_three, Pi.neg_apply]; ring

lemma dot3_neg_right (x y : Fin 3 → ℝ) : dot x (-y) = - dot x y := by
  simp only [dot, Fin.sum_univ_three, Pi.neg_apply]; ring

lemma isUnit3_neg (p : Fin 3 → ℝ) (hp : IsUnit3 p) : IsUnit3 (-p) := by
  unfold IsUnit3
  rw [dot3_neg_left, dot3_neg_right, neg_neg]
  exact hp

lemma lt_one_of_ne (n p : Fin 3 → ℝ) (hn : IsUnit3 n) (hp : IsUnit3 p) (hne : n ≠ p) :
    dot n p < 1 := by
  by_contra hle
  push_neg at hle
  unfold IsUnit3 dot at hn hp
  unfold dot at hle
  rw [Fin.sum_univ_three] at hn hp hle
  have s0 : (n 0 - p 0) ^ 2 = 0 := le_antisymm
    (by nlinarith [sq_nonneg (n 0 - p 0), sq_nonneg (n 1 - p 1), sq_nonneg (n 2 - p 2)])
    (sq_nonneg _)
  have s1 : (n 1 - p 1) ^ 2 = 0 := le_antisymm
    (by nlinarith [sq_nonneg (n 0 - p 0), sq_nonneg (n 1 - p 1), sq_nonneg (n 2 - p 2)])
    (sq_nonneg _)
  have s2 : (n 2 - p 2) ^ 2 = 0 := le_antisymm
    (by nlinarith [sq_nonneg (n 0 - p 0), sq_nonneg (n 1 - p 1), sq_nonneg (n 2 - p 2)])
    (sq_nonneg _)
  have e0 : n 0 = p 0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s0)
  have e1 : n 1 = p 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s1)
  have e2 : n 2 = p 2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s2)
  apply hne
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

lemma gt_neg_one_of_ne (n p : Fin 3 → ℝ) (hn : IsUnit3 n) (hp : IsUnit3 p) (hne : n ≠ -p) :
    -1 < dot n p := by
  have h := lt_one_of_ne n (-p) hn (isUnit3_neg p hp) hne
  rw [dot3_neg_right] at h
  linarith

lemma core (w : World) (α0 B : ℝ) (ha0 : 0 < α0) (hB : 0 < B) (p : Fin 3 → ℝ)
    (hp : IsUnit3 p)
    (h : ∀ n : Fin 3 → ℝ, IsUnit3 n → w.alpha n = α0 * (1 + B * dot n p)) : Result w := by
  have hpp : dot p p = 1 := hp
  have hnp : dot (-p) p = -1 := by rw [dot3_neg_left, hpp]
  have hu : IsUnit3 (-p) := isUnit3_neg p hp
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · intro n hn hne
    rw [h n hn, h p hp, hpp]
    have hlt := lt_one_of_ne n p hn hp hne
    nlinarith [mul_pos (mul_pos ha0 hB) (sub_pos.mpr hlt)]
  · intro n hn hne
    rw [h n hn, h (-p) hu, hnp]
    have hgt := gt_neg_one_of_ne n p hn hp hne
    nlinarith [mul_pos (mul_pos ha0 hB) (show 0 < dot n p + 1 by linarith)]
  · intro n hn h0
    rw [h n hn, h p hp, h (-p) hu, hpp, hnp, h0]
    ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨α0, ha0, A, hA, d, hd, h⟩
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · exact core w α0 (-A) ha0 (by linarith) (-d) (isUnit3_neg d hd)
      (fun n hn => by rw [h n hn, dot3_neg_right]; ring)
  · exact core w α0 A ha0 hpos d hd h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨p, hp, hmax, -, -⟩
  have hne : -p ≠ p := by
    intro heq
    have h1 : dot (-p) p = -1 := by rw [dot3_neg_left, show dot p p = 1 from hp]
    rw [heq] at h1
    have h2 : dot p p = 1 := hp
    linarith
  have hlt := hmax (-p) (isUnit3_neg p hp) hne
  change (1 / 137 : ℝ) < 1 / 137 at hlt
  exact lt_irrefl _ hlt
