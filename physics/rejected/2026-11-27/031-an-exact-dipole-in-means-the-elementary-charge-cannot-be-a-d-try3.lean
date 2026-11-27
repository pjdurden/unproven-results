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
/-- The implied elementary charge is an exact monopole plus dipole on the sky. -/
def ChargeIsDipole (w : World) : Prop :=
  ∃ e0 B : ℝ, ∃ q : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n →
    w.charge n = e0 + B * dot n q

/-- No monopole-plus-dipole profile reproduces the implied elementary charge. -/
def Result (w : World) : Prop := ¬ ChargeIsDipole w

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = -dot x y := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.neg_apply]
  ring

lemma isUnit3_neg {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  have e : dot (-x) (-x) = dot x x := by
    unfold dot
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.neg_apply]
    ring
  show dot (-x) (-x) = 1
  rw [e]
  exact hx

lemma exists_off_axis (d : Fin 3 → ℝ) (hd : IsUnit3 d) :
    ∃ u : Fin 3 → ℝ, IsUnit3 u ∧ dot u d ^ 2 < 1 := by
  have h := hd
  unfold IsUnit3 dot at h
  rw [Fin.sum_univ_three] at h
  by_cases h0 : d 0 ^ 2 < 1
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · show dot ![1, 0, 0] ![1, 0, 0] = 1
      simp [dot, Fin.sum_univ_three]
    · have e : dot ![1, 0, 0] d = d 0 := by simp [dot, Fin.sum_univ_three]
      rw [e]
      exact h0
  · push_neg at h0
    refine ⟨![0, 1, 0], ?_, ?_⟩
    · show dot ![0, 1, 0] ![0, 1, 0] = 1
      simp [dot, Fin.sum_univ_three]
    · have e : dot ![0, 1, 0] d = d 1 := by simp [dot, Fin.sum_univ_three]
      rw [e]
      nlinarith [sq_nonneg (d 2)]

lemma sum_sqrt_lt {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hs : a + b = c + e) (hp : a * b < c * e) :
    Real.sqrt a + Real.sqrt b < Real.sqrt c + Real.sqrt e := by
  have h1 : Real.sqrt a * Real.sqrt b < Real.sqrt c * Real.sqrt e := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_mul hc]
    exact Real.sqrt_lt_sqrt (mul_nonneg ha hb) hp
  have sa := Real.mul_self_sqrt ha
  have sb := Real.mul_self_sqrt hb
  have sc := Real.mul_self_sqrt hc
  have se := Real.mul_self_sqrt he
  have p1 := Real.sqrt_nonneg c
  have p2 := Real.sqrt_nonneg e
  by_contra hn
  push_neg at hn
  have hsq := mul_self_le_mul_self (add_nonneg p1 p2) hn
  nlinarith

/-- Under an exact α-dipole, the antipodal charge sum along the axis is strictly
smaller than along some other unit direction. -/
lemma antipodal_sum_lt (w : World) (hw : Hypothesis w) :
    ∃ p u : Fin 3 → ℝ, IsUnit3 p ∧ IsUnit3 u ∧
      w.charge p + w.charge (-p) < w.charge u + w.charge (-u) := by
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hw
  obtain ⟨u, hu, ht⟩ := exists_off_axis d hd
  refine ⟨d, u, hd, hu, ?_⟩
  have hd' := isUnit3_neg hd
  have hu' := isUnit3_neg hu
  have p1 := w.alpha_pos d hd
  have p2 := w.alpha_pos (-d) hd'
  have p3 := w.alpha_pos u hu
  have p4 := w.alpha_pos (-u) hu'
  have a1 := h d hd
  have a2 := h (-d) hd'
  have a3 := h u hu
  have a4 := h (-u) hu'
  rw [dot_neg_left] at a2 a4
  rw [show dot d d = 1 from hd] at a1 a2
  have hK : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos)
      w.hbar_pos) w.c_pos
  unfold World.charge
  set K := 4 * Real.pi * w.eps0 * w.hbar * w.c with hKdef
  apply sum_sqrt_lt (mul_pos hK p1).le (mul_pos hK p2).le (mul_pos hK p3).le
    (mul_pos hK p4).le
  · rw [a1, a2, a3, a4]
    ring
  · rw [a1, a2, a3, a4]
    have hA2 : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm (pow_ne_zero 2 hA))
    have hKa : 0 < (K * α0) ^ 2 := pow_pos (mul_pos hK hα0) 2
    nlinarith [mul_pos (mul_pos hKa hA2) (sub_pos.mpr ht)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨p, u, hp, hu, hlt⟩ := antipodal_sum_lt w hw
  rintro ⟨e0, B, q, hq⟩
  have s1 : w.charge p + w.charge (-p) = 2 * e0 := by
    rw [hq p hp, hq (-p) (isUnit3_neg hp), dot_neg_left]
    ring
  have s2 : w.charge u + w.charge (-u) = 2 * e0 := by
    rw [hq u hu, hq (-u) (isUnit3_neg hu), dot_neg_left]
    ring
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  intro hR
  apply hR
  refine ⟨Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)), 0, 0, fun n _ => ?_⟩
  rw [zero_mul, add_zero]
  rfl
