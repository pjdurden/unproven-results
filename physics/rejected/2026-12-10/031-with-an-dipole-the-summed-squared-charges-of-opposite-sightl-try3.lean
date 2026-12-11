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
/-- The constant 4π ε₀ ħ c that converts α into e². -/
def kconst (w : World) : ℝ := 4 * Real.pi * w.eps0 * w.hbar * w.c

/-- For some K > 0: every pair of opposite sightlines has the same e(n)² + e(-n)² = K,
the charge sum e(n) + e(-n) is at most √(2K), and some pair falls strictly short. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n + w.charge (-n) ≤ Real.sqrt (2 * K)) ∧
    ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n + w.charge (-n) < Real.sqrt (2 * K)

-- @@ Proof
lemma unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  unfold IsUnit3 dot at hn ⊢
  simp only [Pi.neg_apply, neg_mul_neg]
  exact hn

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma kconst_pos (w : World) : 0 < kconst w := by
  unfold kconst
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos)
    w.hbar_pos) w.c_pos

lemma charge_sq (w : World) (n : Fin 3 → ℝ) (h : 0 ≤ w.alpha n) :
    w.charge n ^ 2 = kconst w * w.alpha n := by
  have hnn : 0 ≤ kconst w * w.alpha n := mul_nonneg (kconst_pos w).le h
  show Real.sqrt (kconst w * w.alpha n) ^ 2 = kconst w * w.alpha n
  exact Real.sq_sqrt hnn

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have hk := kconst_pos w
  have sumsq : ∀ n : Fin 3 → ℝ, IsUnit3 n →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * (kconst w * α0) := by
    intro n hn
    have hn' := unit_neg hn
    rw [charge_sq w n (w.alpha_pos n hn).le, charge_sq w (-n) (w.alpha_pos _ hn').le,
      h n hn, h (-n) hn', dot_neg_left]
    ring
  refine ⟨2 * (kconst w * α0), mul_pos two_pos (mul_pos hk hα0), sumsq, ?_, ?_⟩
  · intro n hn
    have hx : 0 ≤ w.charge n := Real.sqrt_nonneg _
    have hy : 0 ≤ w.charge (-n) := Real.sqrt_nonneg _
    have hs := sumsq n hn
    have hsq : (w.charge n + w.charge (-n)) ^ 2 ≤ 2 * (2 * (kconst w * α0)) := by
      nlinarith [sq_nonneg (w.charge n - w.charge (-n))]
    calc w.charge n + w.charge (-n)
        = Real.sqrt ((w.charge n + w.charge (-n)) ^ 2) :=
          (Real.sqrt_sq (add_nonneg hx hy)).symm
      _ ≤ Real.sqrt (2 * (2 * (kconst w * α0))) := Real.sqrt_le_sqrt hsq
  · refine ⟨d, hd, ?_⟩
    have hd' := unit_neg hd
    have hx2 : w.charge d ^ 2 = kconst w * (α0 * (1 + A * 1)) := by
      rw [charge_sq w d (w.alpha_pos d hd).le, h d hd, show dot d d = 1 from hd]
    have hy2 : w.charge (-d) ^ 2 = kconst w * (α0 * (1 + A * -1)) := by
      rw [charge_sq w (-d) (w.alpha_pos _ hd').le, h (-d) hd', dot_neg_left,
        show dot d d = 1 from hd]
    have hne : w.charge d - w.charge (-d) ≠ 0 := by
      intro h0
      have hxy : w.charge d = w.charge (-d) := by linarith
      rw [hxy] at hx2
      have hz : kconst w * α0 * A = 0 := by linear_combination (hy2 - hx2) / 2
      exact mul_ne_zero (mul_ne_zero hk.ne' hα0.ne') hA hz
    have hpos : 0 < (w.charge d - w.charge (-d)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hs := sumsq d hd
    have hlt : (w.charge d + w.charge (-d)) ^ 2 < 2 * (2 * (kconst w * α0)) := by
      nlinarith
    have hx : 0 ≤ w.charge d := Real.sqrt_nonneg _
    have hy : 0 ≤ w.charge (-d) := Real.sqrt_nonneg _
    calc w.charge d + w.charge (-d)
        = Real.sqrt ((w.charge d + w.charge (-d)) ^ 2) :=
          (Real.sqrt_sq (add_nonneg hx hy)).symm
      _ < Real.sqrt (2 * (2 * (kconst w * α0))) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- A world with the same α in every direction. -/
def constWorld : World :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ), fun _ _ => by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨constWorld, ?_⟩
  rintro ⟨K, _, hsum, _, n, hn, hlt⟩
  have e : constWorld.charge (-n) = constWorld.charge n := rfl
  have hs := hsum n hn
  rw [e] at hs
  rw [e] at hlt
  have hx : 0 ≤ constWorld.charge n := Real.sqrt_nonneg _
  have hK : Real.sqrt (2 * K) = constWorld.charge n + constWorld.charge n := by
    rw [← hs, show 2 * (constWorld.charge n ^ 2 + constWorld.charge n ^ 2)
        = (constWorld.charge n + constWorld.charge n) ^ 2 by ring]
    exact Real.sqrt_sq (add_nonneg hx hx)
  linarith
