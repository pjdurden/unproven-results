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
/-- `n` is a sightline on the great circle with normal `u`. -/
def OnCircle (u n : Fin 3 → ℝ) : Prop := IsUnit3 n ∧ dot n u = 0

/-- Every sightline on the great circle with normal `u` infers the same elementary charge. -/
def UniformCharge (w : World) (u : Fin 3 → ℝ) : Prop :=
  ∀ n m, OnCircle u n → OnCircle u m → w.charge n = w.charge m

/-- There is exactly one great circle (normal determined up to sign) along which the
inferred elementary charge is uniform. -/
def Result (w : World) : Prop :=
  ∃ u, IsUnit3 u ∧ UniformCharge w u ∧
    ∀ v, IsUnit3 v → UniformCharge w v → v = u ∨ v = -u

-- @@ Proof
theorem dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  simp only [dot, Fin.sum_univ_three, Pi.neg_apply]
  ring

theorem isUnit_neg {n : Fin 3 → ℝ} (h : IsUnit3 n) : IsUnit3 (-n) := by
  have h' := h
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

theorem charge_inj (w : World) {n m : Fin 3 → ℝ} (hn : IsUnit3 n) (hm : IsUnit3 m)
    (h : w.charge n = w.charge m) : w.alpha n = w.alpha m := by
  unfold World.charge at h
  have hK : 0 < 4 * Real.pi * w.eps0 * w.hbar * w.c :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos
  have ha := w.alpha_pos n hn
  have hb := w.alpha_pos m hm
  have h2 := (Real.sqrt_inj (mul_pos hK ha).le (mul_pos hK hb).le).mp h
  exact mul_left_cancel₀ hK.ne' h2

theorem parallel_of_perp {v d : Fin 3 → ℝ} (hv : IsUnit3 v) (hd : IsUnit3 d)
    (h : ∀ n, IsUnit3 n → dot n v = 0 → dot n d = 0) : v = d ∨ v = -d := by
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    have := hv
    simp only [IsUnit3, dot, Fin.sum_univ_three] at this
    exact this
  have hd' : d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = 1 := by
    have := hd
    simp only [IsUnit3, dot, Fin.sum_univ_three] at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v 0 * d 0 + v 1 * d 1 + v 2 * d 2 := ⟨_, rfl⟩
  have hsum : (d 0 - s * v 0) ^ 2 + (d 1 - s * v 1) ^ 2 + (d 2 - s * v 2) ^ 2 = 1 - s ^ 2 := by
    linear_combination hd' + s ^ 2 * hv' + 2 * s * hs
  by_cases hpos : 0 < 1 - s ^ 2
  · exfalso
    obtain ⟨r, hr_def⟩ : ∃ r, r = Real.sqrt (1 - s ^ 2) := ⟨_, rfl⟩
    have hr : 0 < r := by rw [hr_def]; exact Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = 1 - s ^ 2 := by rw [hr_def]; exact Real.sq_sqrt hpos.le
    have hrr : r * r ≠ 0 := (mul_pos hr hr).ne'
    have hn : IsUnit3 (fun i => (d i - s * v i) / r) := by
      simp only [IsUnit3, dot, Fin.sum_univ_three, div_mul_div_comm]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hrr]
      linear_combination hsum - hr2
    have hp : dot (fun i => (d i - s * v i) / r) v = 0 := by
      simp only [dot, Fin.sum_univ_three, div_mul_eq_mul_div]
      rw [← add_div, ← add_div, div_eq_zero_iff]
      left
      linear_combination -hs - s * hv'
    have hz := h _ hn hp
    simp only [dot, Fin.sum_univ_three, div_mul_eq_mul_div] at hz
    rw [← add_div, ← add_div, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have e : r ^ 2 = 0 := by linear_combination hz - hd' - s * hs + hr2
      have := pow_pos hr 2
      linarith
    · linarith
  · have hle : 1 - s ^ 2 ≤ 0 := not_lt.mp hpos
    have q0 := sq_nonneg (d 0 - s * v 0)
    have q1 := sq_nonneg (d 1 - s * v 1)
    have q2 := sq_nonneg (d 2 - s * v 2)
    have s0 : (d 0 - s * v 0) ^ 2 = 0 := by linarith
    have s1 : (d 1 - s * v 1) ^ 2 = 0 := by linarith
    have s2 : (d 2 - s * v 2) ^ 2 = 0 := by linarith
    have e0 : d 0 - s * v 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp s0
    have e1 : d 1 - s * v 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp s1
    have e2 : d 2 - s * v 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp s2
    have hs2 : s ^ 2 = 1 := by
      linear_combination hsum - (d 0 - s * v 0) * e0 - (d 1 - s * v 1) * e1
        - (d 2 - s * v 2) * e2
    have hf : (s - 1) * (s + 1) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hf with h1 | h1
    · left
      funext i
      fin_cases i
      · show v 0 = d 0
        linear_combination -e0 - v 0 * h1
      · show v 1 = d 1
        linear_combination -e1 - v 1 * h1
      · show v 2 = d 2
        linear_combination -e2 - v 2 * h1
    · right
      funext i
      fin_cases i
      · show v 0 = -d 0
        linear_combination e0 + v 0 * h1
      · show v 1 = -d 1
        linear_combination e1 + v 1 * h1
      · show v 2 = -d 2
        linear_combination e2 + v 2 * h1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, ha0, A, hA, d, hd, h⟩
  refine ⟨d, hd, ?_, ?_⟩
  · rintro n m ⟨hn, hnd⟩ ⟨hm, hmd⟩
    unfold World.charge
    rw [h n hn, h m hm, hnd, hmd]
  · intro v hv hU
    apply parallel_of_perp hv hd
    intro n hn hnv
    have hn' : OnCircle v (-n) := ⟨isUnit_neg hn, by rw [dot_neg_left, hnv, neg_zero]⟩
    have hc := hU n (-n) ⟨hn, hnv⟩ hn'
    have ha := charge_inj w hn (isUnit_neg hn) hc
    rw [h n hn, h (-n) (isUnit_neg hn), dot_neg_left] at ha
    have hm : (α0 * A) * (2 * dot n d) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp hm with h1 | h1
    · exact absurd h1 (mul_ne_zero ha0.ne' hA)
    · linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨u, -, -, huniq⟩
  have h0 := huniq ![1, 0, 0] (by simp [IsUnit3, dot, Fin.sum_univ_three])
    (fun _ _ _ _ => rfl)
  have h1 := huniq ![0, 1, 0] (by simp [IsUnit3, dot, Fin.sum_univ_three])
    (fun _ _ _ _ => rfl)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  · have a := congrFun h0 0
    have b := congrFun h1 0
    simp only [Matrix.cons_val_zero, Pi.neg_apply] at a b
    linarith
