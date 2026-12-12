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
/-- Antipodal asymmetry of α along sightline `n`: the value in direction `n`
minus the value in the opposite direction. -/
def skyAsym (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Every triad of mutually perpendicular sightlines gives the same positive total
squared antipodal asymmetry, and that total equals the squared asymmetry seen along
some single sightline. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ n m p : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m → IsUnit3 p →
      dot n m = 0 → dot n p = 0 → dot m p = 0 →
      skyAsym w n ^ 2 + skyAsym w m ^ 2 + skyAsym w p ^ 2 = K) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ skyAsym w n ^ 2 = K)

-- @@ Proof
theorem six_sq (x y z u v t : ℝ)
    (h : x * x + y * y + z * z + 2 * (u * u) + 2 * (v * v) + 2 * (t * t) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧ t = 0 := by
  have hx := mul_self_nonneg x
  have hy := mul_self_nonneg y
  have hz := mul_self_nonneg z
  have hu := mul_self_nonneg u
  have hv := mul_self_nonneg v
  have ht := mul_self_nonneg t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply mul_self_eq_zero.mp <;> linarith

theorem parseval_coords (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : ℝ)
    (hn : a0 * a0 + a1 * a1 + a2 * a2 = 1)
    (hm : b0 * b0 + b1 * b1 + b2 * b2 = 1)
    (hp : c0 * c0 + c1 * c1 + c2 * c2 = 1)
    (hab : a0 * b0 + a1 * b1 + a2 * b2 = 0)
    (hac : a0 * c0 + a1 * c1 + a2 * c2 = 0)
    (hbc : b0 * c0 + b1 * c1 + b2 * c2 = 0)
    (hd : d0 * d0 + d1 * d1 + d2 * d2 = 1) :
    (a0 * d0 + a1 * d1 + a2 * d2) ^ 2 + (b0 * d0 + b1 * d1 + b2 * d2) ^ 2
      + (c0 * d0 + c1 * d1 + c2 * d2) ^ 2 = 1 := by
  have hs : (1 - (a0 * a0 + b0 * b0 + c0 * c0)) * (1 - (a0 * a0 + b0 * b0 + c0 * c0))
      + (1 - (a1 * a1 + b1 * b1 + c1 * c1)) * (1 - (a1 * a1 + b1 * b1 + c1 * c1))
      + (1 - (a2 * a2 + b2 * b2 + c2 * c2)) * (1 - (a2 * a2 + b2 * b2 + c2 * c2))
      + 2 * ((a0 * a1 + b0 * b1 + c0 * c1) * (a0 * a1 + b0 * b1 + c0 * c1))
      + 2 * ((a0 * a2 + b0 * b2 + c0 * c2) * (a0 * a2 + b0 * b2 + c0 * c2))
      + 2 * ((a1 * a2 + b1 * b2 + c1 * c2) * (a1 * a2 + b1 * b2 + c1 * c2)) = 0 := by
    linear_combination (a0 * a0 + a1 * a1 + a2 * a2 - 1) * hn
      + (b0 * b0 + b1 * b1 + b2 * b2 - 1) * hm
      + (c0 * c0 + c1 * c1 + c2 * c2 - 1) * hp
      + 2 * (a0 * b0 + a1 * b1 + a2 * b2) * hab
      + 2 * (a0 * c0 + a1 * c1 + a2 * c2) * hac
      + 2 * (b0 * c0 + b1 * c1 + b2 * c2) * hbc
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := six_sq _ _ _ _ _ _ hs
  linear_combination (-(d0 * d0)) * h0 - d1 * d1 * h1 - d2 * d2 * h2
    + 2 * d0 * d1 * h3 + 2 * d0 * d2 * h4 + 2 * d1 * d2 * h5 + hd

theorem parseval3 (n m p d : Fin 3 → ℝ) (hn : IsUnit3 n) (hm : IsUnit3 m)
    (hp : IsUnit3 p) (hnm : dot n m = 0) (hnp : dot n p = 0) (hmp : dot m p = 0)
    (hd : IsUnit3 d) :
    dot n d ^ 2 + dot m d ^ 2 + dot p d ^ 2 = 1 := by
  unfold IsUnit3 at hn hm hp hd
  simp only [dot, Fin.sum_univ_three] at hn hm hp hd hnm hnp hmp ⊢
  exact parseval_coords (n 0) (n 1) (n 2) (m 0) (m 1) (m 2) (p 0) (p 1) (p 2)
    (d 0) (d 1) (d 2) hn hm hp hnm hnp hmp hd

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α0, hα0, A, hA, d, hd, h⟩
  have key : ∀ x : Fin 3 → ℝ, IsUnit3 x → skyAsym w x = 2 * α0 * A * dot x d := by
    intro x hx
    have hx' : IsUnit3 (-x) := by
      have h' := hx
      unfold IsUnit3 dot at h' ⊢
      simp only [Fin.sum_univ_three, Pi.neg_apply] at h' ⊢
      linear_combination h'
    have e : dot (-x) d = -dot x d := by
      unfold dot
      simp only [Fin.sum_univ_three, Pi.neg_apply]
      ring
    unfold skyAsym
    rw [h x hx, h (-x) hx', e]
    ring
  have hne : 2 * α0 * A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hα0.ne') hA
  refine ⟨(2 * α0 * A) ^ 2, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)),
    ?_, d, hd, ?_⟩
  · intro n m p hn hm hp hnm hnp hmp
    rw [key n hn, key m hm, key p hp]
    have hpar := parseval3 n m p d hn hm hp hnm hnp hmp hd
    linear_combination (2 * α0 * A) ^ 2 * hpar
  · rw [key d hd, show dot d d = 1 from hd]
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ),
    fun _ _ => by norm_num⟩, ?_⟩
  rintro ⟨K, hK, hall, -⟩
  have e1 : IsUnit3 ![1, 0, 0] := by simp [IsUnit3, dot, Fin.sum_univ_three]
  have e2 : IsUnit3 ![0, 1, 0] := by simp [IsUnit3, dot, Fin.sum_univ_three]
  have e3 : IsUnit3 ![0, 0, 1] := by simp [IsUnit3, dot, Fin.sum_univ_three]
  have o12 : dot ![1, 0, 0] ![0, 1, 0] = 0 := by simp [dot, Fin.sum_univ_three]
  have o13 : dot ![1, 0, 0] ![0, 0, 1] = 0 := by simp [dot, Fin.sum_univ_three]
  have o23 : dot ![0, 1, 0] ![0, 0, 1] = 0 := by simp [dot, Fin.sum_univ_three]
  have hsum := hall _ _ _ e1 e2 e3 o12 o13 o23
  change ((1 / 137 : ℝ) - 1 / 137) ^ 2 + ((1 / 137 : ℝ) - 1 / 137) ^ 2
    + ((1 / 137 : ℝ) - 1 / 137) ^ 2 = K at hsum
  linarith
