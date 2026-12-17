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
/-- The dipole consequence: antipodal asymmetry exists, antipodal means are isotropic,
and no direction reaches twice the antipodal mean. -/
def Result (w : World) : Prop :=
  (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.alpha n ≠ w.alpha (-n)) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.alpha n + w.alpha (-n) = w.alpha m + w.alpha (-m)) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.alpha n < w.alpha m + w.alpha (-m))

-- @@ Proof
lemma unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  have h' := hn
  unfold IsUnit3 dot at h' ⊢
  simp only [Fin.sum_univ_three, Pi.neg_apply] at h' ⊢
  linear_combination h'

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  simp only [Fin.sum_univ_three, Pi.neg_apply]
  ring

lemma dot_bounds {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d) :
    -1 ≤ dot n d ∧ dot n d ≤ 1 := by
  unfold IsUnit3 dot at hn hd
  unfold dot
  simp only [Fin.sum_univ_three] at hn hd ⊢
  constructor
  · nlinarith [sq_nonneg (n 0 + d 0), sq_nonneg (n 1 + d 1), sq_nonneg (n 2 + d 2)]
  · nlinarith [sq_nonneg (n 0 - d 0), sq_nonneg (n 1 - d 1), sq_nonneg (n 2 - d 2)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hH
  have hdd : dot d d = 1 := hd
  have key : ∀ n, IsUnit3 n → w.alpha n + w.alpha (-n) = 2 * α0 := by
    intro n hn
    rw [h n hn, h (-n) (unit_neg hn), dot_neg_left]
    ring
  have p1 := w.alpha_pos d hd
  rw [h d hd, hdd] at p1
  have p2 := w.alpha_pos (-d) (unit_neg hd)
  rw [h (-d) (unit_neg hd), dot_neg_left, hdd] at p2
  have hA1 : -1 < A := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg hα0.le (by linarith : (0:ℝ) ≤ -1 - A)]
  have hA2 : A < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg hα0.le (by linarith : (0:ℝ) ≤ A - 1)]
  refine ⟨⟨d, hd, ?_⟩, ?_, ?_⟩
  · intro heq
    rw [h d hd, h (-d) (unit_neg hd), dot_neg_left, hdd] at heq
    have hm : α0 * A = 0 := by linear_combination heq / 2
    rcases mul_eq_zero.mp hm with h3 | h3
    · linarith
    · exact hA h3
  · intro n m hn hm
    rw [key n hn, key m hm]
  · intro n m hn hm
    rw [key m hm, h n hn]
    obtain ⟨hx1, hx2⟩ := dot_bounds hn hd
    have hpos : 0 < 1 - A * dot n d := by
      rcases le_total (dot n d) 0 with hx | hx
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + A) (by linarith : (0:ℝ) ≤ -dot n d),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - A) (by linarith : (0:ℝ) ≤ 1 + dot n d)]
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - A) hx,
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 + A) (by linarith : (0:ℝ) ≤ 1 - dot n d)]
    nlinarith [mul_pos hα0 hpos]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨⟨n, _, hne⟩, _, _⟩
  exact hne rfl
