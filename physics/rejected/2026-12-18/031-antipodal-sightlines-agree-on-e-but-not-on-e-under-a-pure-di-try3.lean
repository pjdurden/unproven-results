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
/-- Sum of the elementary charges inferred along two antipodal sightlines. -/
def antipodalCharge (w : World) (n : Fin 3 → ℝ) : ℝ := w.charge n + w.charge (-n)

/-- Antipodal pairs agree on e² + e², but the antipodal sum of e itself has a
maximum that is attained in some direction and missed strictly in another. -/
def Result (w : World) : Prop :=
  (∃ Q : ℝ, 0 < Q ∧ ∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = Q) ∧
  (∃ E : ℝ, (∀ n, IsUnit3 n → antipodalCharge w n ≤ E) ∧
    (∃ n, IsUnit3 n ∧ antipodalCharge w n = E) ∧
    (∃ n, IsUnit3 n ∧ antipodalCharge w n < E))

-- @@ Proof
theorem unit_neg {n : Fin 3 → ℝ} (hn : IsUnit3 n) : IsUnit3 (-n) := by
  have h' := hn
  unfold IsUnit3 dot at h' ⊢
  rw [Fin.sum_univ_three] at h' ⊢
  simp only [Pi.neg_apply]
  linear_combination h'

theorem dot_neg_left (n d : Fin 3 → ℝ) : dot (-n) d = - dot n d := by
  unfold dot
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.neg_apply]
  ring

def kc (w : World) : ℝ := 4 * Real.pi * w.eps0 * w.hbar * w.c

theorem kc_pos (w : World) : 0 < kc w :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.eps0_pos) w.hbar_pos) w.c_pos

theorem charge_eq (w : World) (n : Fin 3 → ℝ) :
    w.charge n = Real.sqrt (kc w * w.alpha n) := rfl

theorem sqrt_pair (z u : ℝ) (hz : 0 < z) (h1 : 0 < z * (1 + u)) (h2 : 0 < z * (1 - u)) :
    Real.sqrt (z * (1 + u)) + Real.sqrt (z * (1 - u)) ≤ 2 * Real.sqrt z ∧
    (u ≠ 0 → Real.sqrt (z * (1 + u)) + Real.sqrt (z * (1 - u)) < 2 * Real.sqrt z) := by
  set a := Real.sqrt (z * (1 + u)) with ha
  set b := Real.sqrt (z * (1 - u)) with hb
  set s := Real.sqrt z with hs
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hs0 : 0 < s := Real.sqrt_pos.mpr hz
  have ha2 : a ^ 2 = z * (1 + u) := Real.sq_sqrt h1.le
  have hb2 : b ^ 2 = z * (1 - u) := Real.sq_sqrt h2.le
  have hs2 : s ^ 2 = z := Real.sq_sqrt hz.le
  have key : (2 * s) ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by
    linear_combination 4 * hs2 - 2 * ha2 - 2 * hb2
  constructor
  · nlinarith [sq_nonneg (a - b), key, hs0, ha0, hb0, sq_nonneg (a + b - 2 * s)]
  · intro hu
    have hne : a - b ≠ 0 := by
      intro hab
      have hab' : a = b := by linarith
      rw [hab'] at ha2
      have hzu : z * u = 0 := by linear_combination (hb2 - ha2) / 2
      rcases mul_eq_zero.mp hzu with h | h
      · linarith
      · exact hu h
    have hpos : 0 < (a - b) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    nlinarith [hpos, key, hs0, ha0, hb0, sq_nonneg (a + b - 2 * s)]

theorem exists_perp (d : Fin 3 → ℝ) : ∃ m : Fin 3 → ℝ, IsUnit3 m ∧ dot m d = 0 := by
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · show dot ![1, 0, 0] ![1, 0, 0] = 1
      simp [dot, Fin.sum_univ_three]
    · simp [dot, Fin.sum_univ_three, h.1]
  · have hq : 0 < d 0 ^ 2 + d 1 ^ 2 := by
      rcases not_and_or.mp h with h0 | h1
      · have := lt_of_le_of_ne (sq_nonneg (d 0)) (Ne.symm (pow_ne_zero 2 h0))
        nlinarith [sq_nonneg (d 1)]
      · have := lt_of_le_of_ne (sq_nonneg (d 1)) (Ne.symm (pow_ne_zero 2 h1))
        nlinarith [sq_nonneg (d 0)]
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = d 0 ^ 2 + d 1 ^ 2 :=
      ⟨Real.sqrt _, Real.sqrt_pos.mpr hq, Real.sq_sqrt hq.le⟩
    refine ⟨![-(d 1) / r, d 0 / r, 0], ?_, ?_⟩
    · have e2 : dot ![-(d 1) / r, d 0 / r, 0] ![-(d 1) / r, d 0 / r, 0]
          = -(d 1) / r * (-(d 1) / r) + d 0 / r * (d 0 / r) + 0 * 0 := by
        first
          | (unfold dot; rw [Fin.sum_univ_three]; done)
          | (unfold dot; rw [Fin.sum_univ_three]; rfl)
          | simp [dot, Fin.sum_univ_three]
          | (simp [dot, Fin.sum_univ_three]; ring)
      have e3 : -(d 1) / r * (-(d 1) / r) + d 0 / r * (d 0 / r) + 0 * 0
          = (d 0 ^ 2 + d 1 ^ 2) / r ^ 2 := by ring
      show dot _ _ = 1
      rw [e2, e3, ← hr2]
      exact div_self (pow_ne_zero 2 hr.ne')
    · have e : dot ![-(d 1) / r, d 0 / r, 0] d
          = -(d 1) / r * d 0 + d 0 / r * d 1 + 0 * d 2 := by
        first
          | (unfold dot; rw [Fin.sum_univ_three]; done)
          | (unfold dot; rw [Fin.sum_univ_three]; rfl)
          | simp [dot, Fin.sum_univ_three]
          | (simp [dot, Fin.sum_univ_three]; ring)
      rw [e]
      ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hw
  have hK := kc_pos w
  have hz : 0 < kc w * α0 := mul_pos hK hα0
  have hpos : ∀ n, IsUnit3 n → 0 < kc w * α0 * (1 + A * dot n d) := by
    intro n hn
    have e : kc w * α0 * (1 + A * dot n d) = kc w * w.alpha n := by
      rw [h n hn]; ring
    rw [e]
    exact mul_pos hK (w.alpha_pos n hn)
  have hneg : ∀ n, IsUnit3 n → 0 < kc w * α0 * (1 - A * dot n d) := by
    intro n hn
    have e : kc w * α0 * (1 - A * dot n d) = kc w * w.alpha (-n) := by
      rw [h (-n) (unit_neg hn), dot_neg_left]; ring
    rw [e]
    exact mul_pos hK (w.alpha_pos (-n) (unit_neg hn))
  have hform : ∀ n, IsUnit3 n →
      w.charge n = Real.sqrt (kc w * α0 * (1 + A * dot n d)) ∧
      w.charge (-n) = Real.sqrt (kc w * α0 * (1 - A * dot n d)) := by
    intro n hn
    refine ⟨?_, ?_⟩
    · rw [charge_eq, h n hn]
      congr 1
      ring
    · rw [charge_eq, h (-n) (unit_neg hn), dot_neg_left]
      congr 1
      ring
  refine ⟨⟨2 * (kc w * α0), by linarith, fun n hn => ?_⟩,
    ⟨2 * Real.sqrt (kc w * α0), fun n hn => ?_, ?_, ⟨d, hd, ?_⟩⟩⟩
  · rw [(hform n hn).1, (hform n hn).2, Real.sq_sqrt (hpos n hn).le,
      Real.sq_sqrt (hneg n hn).le]
    ring
  · unfold antipodalCharge
    rw [(hform n hn).1, (hform n hn).2]
    exact (sqrt_pair (kc w * α0) (A * dot n d) hz (hpos n hn) (hneg n hn)).1
  · obtain ⟨m, hm, hm0⟩ := exists_perp d
    refine ⟨m, hm, ?_⟩
    unfold antipodalCharge
    rw [(hform m hm).1, (hform m hm).2, hm0]
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    ring
  · unfold antipodalCharge
    rw [(hform d hd).1, (hform d hd).2]
    refine (sqrt_pair (kc w * α0) (A * dot d d) hz (hpos d hd) (hneg d hd)).2 ?_
    rw [show dot d d = 1 from hd, mul_one]
    exact hA

def flatWorld : World :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ), fun _ _ => by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨flatWorld, ?_⟩
  rintro ⟨_, E, _, ⟨n, _, hn⟩, ⟨m, _, hm⟩⟩
  have e : antipodalCharge flatWorld m = antipodalCharge flatWorld n := rfl
  linarith
