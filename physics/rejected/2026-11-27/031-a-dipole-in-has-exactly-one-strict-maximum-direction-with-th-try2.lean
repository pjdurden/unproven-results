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
/-- The sky has a single direction `p` where the line-of-sight fine-structure constant
is strictly largest, and its antipode `-p` is the single direction where it is
strictly smallest. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧ ∀ n : Fin 3 → ℝ, IsUnit3 n →
    (n ≠ p → w.alpha n < w.alpha p) ∧ (n ≠ -p → w.alpha (-p) < w.alpha n)

-- @@ Proof
lemma unit_neg {d : Fin 3 → ℝ} (hd : IsUnit3 d) : IsUnit3 (-d) := by
  have h' := hd
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

lemma dot_neg_right (n d : Fin 3 → ℝ) : dot n (-d) = - dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma dot_lt_one {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d) (hne : n ≠ d) :
    dot n d < 1 := by
  unfold IsUnit3 dot at hn hd
  unfold dot
  rw [Fin.sum_univ_three] at hn hd ⊢
  by_contra hle
  push_neg at hle
  have hsq : (n 0 - d 0) ^ 2 + (n 1 - d 1) ^ 2 + (n 2 - d 2) ^ 2
      = 2 - 2 * (n 0 * d 0 + n 1 * d 1 + n 2 * d 2) := by
    linear_combination hn + hd
  have q0 := sq_nonneg (n 0 - d 0)
  have q1 := sq_nonneg (n 1 - d 1)
  have q2 := sq_nonneg (n 2 - d 2)
  have s0 : (n 0 - d 0) ^ 2 = 0 := by
    refine le_antisymm ?_ q0
    linarith
  have s1 : (n 1 - d 1) ^ 2 = 0 := by
    refine le_antisymm ?_ q1
    linarith
  have s2 : (n 2 - d 2) ^ 2 = 0 := by
    refine le_antisymm ?_ q2
    linarith
  have e0 : n 0 = d 0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s0)
  have e1 : n 1 = d 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s1)
  have e2 : n 2 = d 2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s2)
  apply hne
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a0, ha0, A, hA, d, hd, h⟩
  have hd' : IsUnit3 (-d) := unit_neg hd
  have hdd : dot d d = 1 := hd
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · refine ⟨-d, hd', fun n hn => ⟨fun hne => ?_, fun hne => ?_⟩⟩
    · have hx : dot n (-d) < 1 := dot_lt_one hn hd' hne
      rw [dot_neg_right] at hx
      rw [h n hn, h (-d) hd', dot_neg_left, hdd]
      nlinarith [mul_pos (mul_pos ha0 (neg_pos.mpr hneg)) (show 0 < 1 + dot n d by linarith)]
    · rw [neg_neg] at hne ⊢
      have hx : dot n d < 1 := dot_lt_one hn hd hne
      rw [h d hd, h n hn, hdd]
      nlinarith [mul_pos (mul_pos ha0 (neg_pos.mpr hneg)) (sub_pos.mpr hx)]
  · refine ⟨d, hd, fun n hn => ⟨fun hne => ?_, fun hne => ?_⟩⟩
    · have hx : dot n d < 1 := dot_lt_one hn hd hne
      rw [h n hn, h d hd, hdd]
      nlinarith [mul_pos (mul_pos ha0 hpos) (sub_pos.mpr hx)]
    · have hx : dot n (-d) < 1 := dot_lt_one hn hd' hne
      rw [dot_neg_right] at hx
      rw [h (-d) hd', h n hn, dot_neg_left, hdd]
      nlinarith [mul_pos (mul_pos ha0 hpos) (show 0 < 1 + dot n d by linarith)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨p, hp, hres⟩
  have hp' : IsUnit3 (-p) := unit_neg hp
  have hne : -p ≠ p := by
    intro hcon
    have h0 : ∀ i, p i = 0 := fun i => by
      have := congrFun hcon i
      simp only [Pi.neg_apply] at this
      linarith
    have hp2 := hp
    unfold IsUnit3 dot at hp2
    rw [Fin.sum_univ_three, h0 0, h0 1, h0 2] at hp2
    norm_num at hp2
  have hlt := (hres (-p) hp').1 hne
  exact (lt_irrefl (1 / 137 : ℝ)) hlt
