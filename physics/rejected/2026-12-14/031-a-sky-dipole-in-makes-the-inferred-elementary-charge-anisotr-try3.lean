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
/-- If α has a true sky dipole, with c, ħ, ε₀ fixed, the elementary charge
e(n) = √(4π ε₀ ħ c α(n)) cannot be made direction independent by averaging
opposite skies, and it is not of dipole form (constant, or a dipole about
any axis). -/
def Result (w : World) : Prop :=
  (∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧
      w.charge n + w.charge (-n) ≠ w.charge m + w.charge (-m)) ∧
  ¬ ∃ e0 B : ℝ, ∃ d' : Fin 3 → ℝ,
      ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n = e0 * (1 + B * dot n d')

-- @@ Proof
def kappa (w : World) : ℝ := 4 * Real.pi * w.eps0 * w.hbar * w.c

lemma kappa_pos (w : World) : 0 < kappa w := by
  unfold kappa
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos)
    w.hbar_pos) w.c_pos

lemma charge_sq (w : World) {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    w.charge n ^ 2 = kappa w * w.alpha n := by
  unfold World.charge
  exact Real.sq_sqrt (mul_pos (kappa_pos w) (w.alpha_pos n hn)).le

lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma isUnit3_neg {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 at *
  simp only [dot, Pi.neg_apply, neg_mul_neg]
  exact hx

lemma exists_basis_off_axis {d : Fin 3 → ℝ} (hd : IsUnit3 d) :
    ∃ b : Fin 3 → ℝ, IsUnit3 b ∧ dot b d ^ 2 < 1 := by
  have h : d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = 1 := by
    have h' := hd
    unfold IsUnit3 dot at h'
    rw [Fin.sum_univ_three] at h'
    exact h'
  by_cases h0 : d 0 ^ 2 < 1
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · show dot ![1, 0, 0] ![1, 0, 0] = 1
      simp [dot, Fin.sum_univ_three]
    · have e : dot ![1, 0, 0] d = d 0 := by simp [dot, Fin.sum_univ_three]
      rw [e]
      exact h0
  · by_cases h1 : d 1 ^ 2 < 1
    · refine ⟨![0, 1, 0], ?_, ?_⟩
      · show dot ![0, 1, 0] ![0, 1, 0] = 1
        simp [dot, Fin.sum_univ_three]
      · have e : dot ![0, 1, 0] d = d 1 := by simp [dot, Fin.sum_univ_three]
        rw [e]
        exact h1
    · refine ⟨![0, 0, 1], ?_, ?_⟩
      · show dot ![0, 0, 1] ![0, 0, 1] = 1
        simp [dot, Fin.sum_univ_three]
      · have e : dot ![0, 0, 1] d = d 2 := by simp [dot, Fin.sum_univ_three]
        rw [e]
        push_neg at h0 h1
        nlinarith [sq_nonneg (d 2), sq_nonneg (d 0), sq_nonneg (d 1)]

lemma antipodal_varies (w : World) (hw : Hypothesis w) :
    ∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧
      w.charge n + w.charge (-n) ≠ w.charge m + w.charge (-m) := by
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hw
  obtain ⟨b, hb, ht⟩ := exists_basis_off_axis hd
  refine ⟨d, b, hd, hb, fun hs => ?_⟩
  have hdd : dot d d = 1 := hd
  have hnd : dot (-d) d = -1 := by rw [dot_neg_left, hdd]
  have hnb : dot (-b) d = - dot b d := dot_neg_left b d
  have a1 := h d hd
  have a2 := h (-d) (isUnit3_neg hd)
  have a3 := h b hb
  have a4 := h (-b) (isUnit3_neg hb)
  have hx := charge_sq w hd
  have hy := charge_sq w (isUnit3_neg hd)
  have hu := charge_sq w hb
  have hv := charge_sq w (isUnit3_neg hb)
  have hsum : kappa w * w.alpha d + kappa w * w.alpha (-d)
      = kappa w * w.alpha b + kappa w * w.alpha (-b) := by
    rw [a1, a2, a3, a4, hnd, hnb, hdd]
    ring
  have hp : w.charge d * w.charge (-d) = w.charge b * w.charge (-b) := by
    linear_combination
      (w.charge d + w.charge (-d) + w.charge b + w.charge (-b)) / 2 * hs
      - (1 / 2) * (hx + hy - hu - hv) - (1 / 2) * hsum
  have hxy : kappa w * w.alpha d * (kappa w * w.alpha (-d))
      = kappa w * w.alpha b * (kappa w * w.alpha (-b)) := by
    calc kappa w * w.alpha d * (kappa w * w.alpha (-d))
        = w.charge d ^ 2 * w.charge (-d) ^ 2 := by rw [hx, hy]
      _ = (w.charge d * w.charge (-d)) ^ 2 := by ring
      _ = (w.charge b * w.charge (-b)) ^ 2 := by rw [hp]
      _ = w.charge b ^ 2 * w.charge (-b) ^ 2 := by ring
      _ = kappa w * w.alpha b * (kappa w * w.alpha (-b)) := by rw [hu, hv]
  rw [a1, a2, a3, a4, hnd, hnb, hdd] at hxy
  have key : (kappa w * α0) ^ 2 * (A ^ 2 * (1 - dot b d ^ 2)) = 0 := by
    linear_combination -hxy
  have hK : (kappa w * α0) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_pos (kappa_pos w) hα0).ne'
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have h1t : 1 - dot b d ^ 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - dot b d ^ 2).ne'
  exact mul_ne_zero hK (mul_ne_zero hA2 h1t) key

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  refine ⟨antipodal_varies w hw, ?_⟩
  rintro ⟨e0, B, d', he⟩
  have hconst : ∀ n, IsUnit3 n → w.charge n + w.charge (-n) = 2 * e0 := by
    intro n hn
    rw [he n hn, he (-n) (isUnit3_neg hn), dot_neg_left]
    ring
  obtain ⟨n, m, hn, hm, hne⟩ := antipodal_varies w hw
  exact hne (by rw [hconst n hn, hconst m hm])

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨_, hQ⟩
  apply hQ
  refine ⟨Real.sqrt (4 * Real.pi * 1 * 1 * 1 * (1 / 137)), 0, 0, fun n _ => ?_⟩
  rw [zero_mul, add_zero, mul_one]
  rfl
