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
/-- Elementary charge inferred from the antipodally averaged fine-structure constant
along the sightline pair `n`, `-n`. -/
def avgCharge (w : World) (n : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * w.eps0 * w.hbar * w.c * ((w.alpha n + w.alpha (-n)) / 2))

/-- There is an axis `d` such that the antipodal mean of the elementary charge never
exceeds the charge from the antipodal mean of α, with equality exactly on the
great circle perpendicular to `d`. -/
def Result (w : World) : Prop :=
  ∃ d : Fin 3 → ℝ, IsUnit3 d ∧ ∀ n : Fin 3 → ℝ, IsUnit3 n →
    (w.charge n + w.charge (-n)) / 2 ≤ avgCharge w n ∧
    ((w.charge n + w.charge (-n)) / 2 = avgCharge w n ↔ dot n d = 0)

-- @@ Proof
lemma sqrt_avg_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x + Real.sqrt y) / 2 ≤ Real.sqrt ((x + y) / 2) := by
  have hs := Real.sqrt_nonneg x
  have ht := Real.sqrt_nonneg y
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have e : (Real.sqrt x + Real.sqrt y) / 2
      = Real.sqrt (((Real.sqrt x + Real.sqrt y) / 2) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  rw [e]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), h1, h2]

lemma sqrt_avg_eq_iff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x + Real.sqrt y) / 2 = Real.sqrt ((x + y) / 2) ↔ x = y := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  constructor
  · intro h
    have hxy : 0 ≤ (x + y) / 2 := by positivity
    have h3 : ((Real.sqrt x + Real.sqrt y) / 2) ^ 2 = (x + y) / 2 := by
      rw [h, Real.sq_sqrt hxy]
    have h4 : (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by nlinarith [h1, h2, h3]
    have h5 : Real.sqrt x - Real.sqrt y = 0 := (pow_eq_zero_iff two_ne_zero).mp h4
    have h6 : Real.sqrt x = Real.sqrt y := by linarith
    calc x = Real.sqrt x ^ 2 := h1.symm
      _ = Real.sqrt y ^ 2 := by rw [h6]
      _ = y := h2
  · rintro rfl
    rw [show (x + x) / 2 = x by ring]
    ring

lemma neg_unit {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  have h' := hn
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

lemma dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  simp only [Fin.sum_univ_three, Pi.neg_apply]
  ring

lemma charge_avg_of_symm (w : World) (n : Fin 3 → ℝ) (h : w.alpha (-n) = w.alpha n) :
    (w.charge n + w.charge (-n)) / 2 = avgCharge w n := by
  unfold World.charge avgCharge
  rw [h, show (w.alpha n + w.alpha n) / 2 = w.alpha n by ring]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a0, ha0, A, hA, d, hd, h⟩
  refine ⟨d, hd, fun n hn => ?_⟩
  have hn' : IsUnit3 (-n) := neg_unit hn
  have hdot : dot (-n) d = - dot n d := dot_neg_left n d
  have ha := w.alpha_pos n hn
  have hb := w.alpha_pos (-n) hn'
  have hK : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c := by
    have := w.c_pos
    have := w.hbar_pos
    have := w.eps0_pos
    have := Real.pi_pos
    positivity
  have key : avgCharge w n = Real.sqrt
      ((4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha n +
        4 * Real.pi * w.eps0 * w.hbar * w.c * w.alpha (-n)) / 2) := by
    unfold avgCharge
    congr 1
    ring
  rw [key]
  unfold World.charge
  refine ⟨sqrt_avg_le _ _ (mul_pos hK ha).le (mul_pos hK hb).le, ?_⟩
  rw [sqrt_avg_eq_iff _ _ (mul_pos hK ha).le (mul_pos hK hb).le]
  rw [h n hn, h (-n) hn', hdot]
  constructor
  · intro he
    have h7 : (4 * Real.pi * w.eps0 * w.hbar * w.c * a0 * A) * (2 * dot n d) = 0 := by
      linear_combination he
    have hne : 4 * Real.pi * w.eps0 * w.hbar * w.c * a0 * A ≠ 0 :=
      mul_ne_zero (mul_ne_zero hK.ne' ha0.ne') hA
    have h8 := (mul_eq_zero.mp h7).resolve_left hne
    linarith
  · intro h0
    rw [h0]
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨d, hd, h⟩
  have h1 := ((h d hd).2).mp (charge_avg_of_symm _ d rfl)
  have h2 : dot d d = 1 := hd
  linarith
