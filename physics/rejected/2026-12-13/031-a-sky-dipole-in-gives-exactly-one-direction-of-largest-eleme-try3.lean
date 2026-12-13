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
/-- The elementary charge has a unique maximizing sky direction `p`, a unique minimizing
direction which is exactly its antipode `-p`, and on the great circle perpendicular to `p`
the squared charge equals the mean of the squared extreme charges. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n, IsUnit3 n → ((∀ m, IsUnit3 m → w.charge m ≤ w.charge n) ↔ n = p)) ∧
    (∀ n, IsUnit3 n → ((∀ m, IsUnit3 m → w.charge n ≤ w.charge m) ↔ n = -p)) ∧
    (∀ m, IsUnit3 m → dot m p = 0 →
      w.charge m ^ 2 = (w.charge p ^ 2 + w.charge (-p) ^ 2) / 2)

-- @@ Proof
lemma dot_neg_right (n d : Fin 3 → ℝ) : dot n (-d) = - dot n d := by
  unfold dot
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma isUnit3_neg {d : Fin 3 → ℝ} (h : IsUnit3 d) : IsUnit3 (-d) := by
  unfold IsUnit3 at h ⊢
  rw [dot_neg_left, dot_neg_right, neg_neg]
  exact h

lemma dot_le_one {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d) : dot n d ≤ 1 := by
  unfold IsUnit3 at hn hd
  unfold dot at hn hd ⊢
  rw [Fin.sum_univ_three] at hn hd ⊢
  nlinarith [sq_nonneg (n 0 - d 0), sq_nonneg (n 1 - d 1), sq_nonneg (n 2 - d 2)]

lemma eq_of_dot_eq_one {n d : Fin 3 → ℝ} (hn : IsUnit3 n) (hd : IsUnit3 d)
    (h : dot n d = 1) : n = d := by
  unfold IsUnit3 at hn hd
  unfold dot at hn hd h
  rw [Fin.sum_univ_three] at hn hd h
  have h0 : (n 0 - d 0) * (n 0 - d 0) + (n 1 - d 1) * (n 1 - d 1)
      + (n 2 - d 2) * (n 2 - d 2) = 0 := by
    linear_combination hn + hd - 2 * h
  have a0 : (n 0 - d 0) * (n 0 - d 0) = 0 := by
    nlinarith [mul_self_nonneg (n 0 - d 0), mul_self_nonneg (n 1 - d 1),
      mul_self_nonneg (n 2 - d 2)]
  have a1 : (n 1 - d 1) * (n 1 - d 1) = 0 := by
    nlinarith [mul_self_nonneg (n 0 - d 0), mul_self_nonneg (n 1 - d 1),
      mul_self_nonneg (n 2 - d 2)]
  have a2 : (n 2 - d 2) * (n 2 - d 2) = 0 := by
    nlinarith [mul_self_nonneg (n 0 - d 0), mul_self_nonneg (n 1 - d 1),
      mul_self_nonneg (n 2 - d 2)]
  have b0 := mul_self_eq_zero.mp a0
  have b1 := mul_self_eq_zero.mp a1
  have b2 := mul_self_eq_zero.mp a2
  ext i
  fin_cases i
  · show n 0 = d 0
    linarith
  · show n 1 = d 1
    linarith
  · show n 2 = d 2
    linarith

lemma K_pos (w : World) : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

lemma charge_sq {w : World} {n : Fin 3 → ℝ} (hn : IsUnit3 n) :
    w.charge n ^ 2 = 4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n := by
  unfold World.charge
  exact Real.sq_sqrt (mul_pos (K_pos w) (w.alpha_pos n hn)).le

lemma charge_le_iff {w : World} {n m : Fin 3 → ℝ} (hn : IsUnit3 n) (hm : IsUnit3 m) :
    w.charge m ≤ w.charge n ↔ w.alpha m ≤ w.alpha n := by
  have hK := K_pos w
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have h2 := Real.sqrt_lt_sqrt (mul_pos hK (w.alpha_pos n hn)).le
      (mul_lt_mul_of_pos_left hlt hK)
    unfold World.charge at h
    linarith
  · intro h
    unfold World.charge
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hK.le)

lemma core (w : World) (a0 B : ℝ) (ha0 : 0 < a0) (hB : 0 < B) (p : Fin 3 → ℝ)
    (hp : IsUnit3 p) (h : ∀ n, IsUnit3 n → w.alpha n = a0 * (1 + B * dot n p)) :
    Result w := by
  have hpp : dot p p = 1 := hp
  have hpn := isUnit3_neg hp
  have hab := mul_pos ha0 hB
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · intro hmax
      have h1 := hmax p hp
      rw [charge_le_iff hn hp, h n hn, h p hp, hpp] at h1
      have hle := dot_le_one hn hp
      have h2 : dot n p = 1 := le_antisymm hle (by nlinarith)
      exact eq_of_dot_eq_one hn hp h2
    · intro hnp m hm
      rw [hnp, charge_le_iff hp hm, h m hm, h p hp, hpp]
      have hle := dot_le_one hm hp
      nlinarith
  · intro n hn
    constructor
    · intro hmin
      have h1 := hmin (-p) hpn
      rw [charge_le_iff hpn hn, h n hn, h (-p) hpn, dot_neg_left, hpp] at h1
      have hlow : -1 ≤ dot n p := by
        have := dot_le_one hn hpn
        rw [dot_neg_right] at this
        linarith
      have h2 : dot n (-p) = 1 := by
        rw [dot_neg_right]
        have : dot n p ≤ -1 := by nlinarith
        linarith
      exact eq_of_dot_eq_one hn hpn h2
    · intro hnp m hm
      rw [hnp, charge_le_iff hm hpn, h (-p) hpn, h m hm, dot_neg_left, hpp]
      have hlow : -1 ≤ dot m p := by
        have := dot_le_one hm hpn
        rw [dot_neg_right] at this
        linarith
      nlinarith
  · intro m hm hmp
    rw [charge_sq hm, charge_sq hp, charge_sq hpn, h m hm, h p hp, h (-p) hpn, hmp,
      dot_neg_left, hpp]
    ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨a0, ha0, A, hA, d, hd, h⟩ := hw
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · apply core w a0 (-A) ha0 (by linarith) (-d) (isUnit3_neg hd)
    intro n hn
    rw [h n hn, dot_neg_right]
    ring
  · exact core w a0 A ha0 hpos d hd h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨p, hp, hmax, -, -⟩
  have hpn := isUnit3_neg hp
  have key : -p = p := (hmax (-p) hpn).mp (fun m _ => le_of_eq rfl)
  have e : dot (-p) p = dot p p := by rw [key]
  rw [dot_neg_left] at e
  unfold IsUnit3 at hp
  linarith
