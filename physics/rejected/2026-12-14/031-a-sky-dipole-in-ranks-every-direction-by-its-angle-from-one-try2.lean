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
/-- The variation of α over the sky is ordered purely by angle from one axis `p`:
α is strictly larger the closer a direction is to `p`, it peaks only at `p`, and it
bottoms out only at the antipode `-p`. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ m m' : Fin 3 → ℝ, IsUnit3 m → IsUnit3 m' →
      (w.alpha m < w.alpha m' ↔ dot m p < dot m' p)) ∧
    (∀ m : Fin 3 → ℝ, IsUnit3 m → m ≠ p → w.alpha m < w.alpha p) ∧
    (∀ m : Fin 3 → ℝ, IsUnit3 m → m ≠ -p → w.alpha (-p) < w.alpha m)

-- @@ Proof
lemma unit_neg {p : Fin 3 → ℝ} (hp : IsUnit3 p) : IsUnit3 (-p) := by
  have h' := hp
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

lemma dot_neg_right (m p : Fin 3 → ℝ) : dot m (-p) = -dot m p := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma dot_neg_left (m p : Fin 3 → ℝ) : dot (-m) p = -dot m p := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

lemma dot_lt_one {m p : Fin 3 → ℝ} (hm : IsUnit3 m) (hp : IsUnit3 p) (hne : m ≠ p) :
    dot m p < 1 := by
  by_contra hge
  push_neg at hge
  apply hne
  unfold IsUnit3 dot at hm hp
  unfold dot at hge
  rw [Fin.sum_univ_three] at hm hp hge
  have key : (m 0 - p 0) ^ 2 + (m 1 - p 1) ^ 2 + (m 2 - p 2) ^ 2
      = 2 - 2 * (m 0 * p 0 + m 1 * p 1 + m 2 * p 2) := by
    linear_combination hm + hp
  have s0 := sq_nonneg (m 0 - p 0)
  have s1 := sq_nonneg (m 1 - p 1)
  have s2 := sq_nonneg (m 2 - p 2)
  have a0 : (m 0 - p 0) ^ 2 = 0 := le_antisymm (by linarith) s0
  have a1 : (m 1 - p 1) ^ 2 = 0 := le_antisymm (by linarith) s1
  have a2 : (m 2 - p 2) ^ 2 = 0 := le_antisymm (by linarith) s2
  have e0 : m 0 = p 0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp a0)
  have e1 : m 1 = p 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp a1)
  have e2 : m 2 = p 2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp a2)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

lemma ordered_of_affine (w : World) (a c : ℝ) (hc : 0 < c) (p : Fin 3 → ℝ)
    (hp : IsUnit3 p) (h : ∀ m, IsUnit3 m → w.alpha m = a + c * dot m p) : Result w := by
  have mono : ∀ m m' : Fin 3 → ℝ, IsUnit3 m → IsUnit3 m' →
      (w.alpha m < w.alpha m' ↔ dot m p < dot m' p) := by
    intro m m' hm hm'
    rw [h m hm, h m' hm']
    constructor
    · intro hlt
      by_contra hge
      push_neg at hge
      have := mul_le_mul_of_nonneg_left hge hc.le
      linarith
    · intro hlt
      have := mul_lt_mul_of_pos_left hlt hc
      linarith
  refine ⟨p, hp, mono, ?_, ?_⟩
  · intro m hm hne
    have h1 := dot_lt_one hm hp hne
    exact (mono m p hm hp).2 (by rw [show dot p p = 1 from hp]; exact h1)
  · intro m hm hne
    have hnp := unit_neg hp
    have h1 := dot_lt_one hm hnp hne
    rw [dot_neg_right] at h1
    have h2 : dot (-p) p = -1 := by
      rw [dot_neg_left, show dot p p = 1 from hp]
    exact (mono (-p) m hnp hm).2 (by rw [h2]; linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a0, ha0, A, hA, d, hd, h⟩
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · have hc : 0 < -(a0 * A) := by
      have := mul_neg_of_pos_of_neg ha0 hneg
      linarith
    refine ordered_of_affine w a0 (-(a0 * A)) hc (-d) (unit_neg hd) ?_
    intro m hm
    rw [h m hm, dot_neg_right]
    ring
  · refine ordered_of_affine w a0 (a0 * A) (mul_pos ha0 hpos) d hd ?_
    intro m hm
    rw [h m hm]
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨p, hp, -, hmax, -⟩
  have hne : -p ≠ p := by
    intro heq
    have hz : p = 0 := by
      funext i
      have hi := congrFun heq i
      simp only [Pi.neg_apply] at hi
      show p i = 0
      linarith
    have h1 : dot p p = 1 := hp
    rw [hz] at h1
    simp [dot] at h1
  have hlt := hmax (-p) (unit_neg hp) hne
  change (1 / 137 : ℝ) < 1 / 137 at hlt
  linarith
