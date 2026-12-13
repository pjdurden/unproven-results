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
/-- Half the difference of α between direction `n` and its antipode `-n`. -/
def antipodalSplit (w : World) (n : Fin 3 → ℝ) : ℝ := (w.alpha n - w.alpha (-n)) / 2

/-- Three mutually orthogonal unit sky directions. -/
def OrthoFrame (u v x : Fin 3 → ℝ) : Prop :=
  IsUnit3 u ∧ IsUnit3 v ∧ IsUnit3 x ∧ dot u v = 0 ∧ dot u x = 0 ∧ dot v x = 0

/-- There is a positive anisotropy power `D` that every orthonormal frame of sightline
pairs recovers exactly. -/
def Result (w : World) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u v x : Fin 3 → ℝ, OrthoFrame u v x →
    antipodalSplit w u ^ 2 + antipodalSplit w v ^ 2 + antipodalSplit w x ^ 2 = D

-- @@ Proof
lemma dot_neg_left (x y : Fin 3 → ℝ) : dot (-x) y = - dot x y := by
  simp only [dot, Fin.sum_univ_three, Pi.neg_apply]
  ring

lemma unit_neg {x : Fin 3 → ℝ} (hx : IsUnit3 x) : IsUnit3 (-x) := by
  unfold IsUnit3 at hx ⊢
  have e : dot (-x) (-x) = dot x x := by
    simp only [dot, Fin.sum_univ_three, Pi.neg_apply]
    ring
  rw [e]
  exact hx

lemma parseval3 (u v x d : Fin 3 → ℝ) (hu : dot u u = 1) (hv : dot v v = 1)
    (hx : dot x x = 1) (huv : dot u v = 0) (hux : dot u x = 0) (hvx : dot v x = 0) :
    dot u d ^ 2 + dot v d ^ 2 + dot x d ^ 2 = dot d d := by
  simp only [dot, Fin.sum_univ_three] at hu hv hx huv hux hvx
  have h1 : Matrix.of ![u, v, x] * (Matrix.of ![u, v, x]).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination hu
        | linear_combination hv
        | linear_combination hx
        | linear_combination huv
        | linear_combination hux
        | linear_combination hvx
  have h2 : (Matrix.of ![u, v, x]).transpose * Matrix.of ![u, v, x] = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | (rw [← Matrix.inv_eq_right_inv h1]
         exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h1))
  have c00 := congrFun (congrFun h2 0) 0
  have c11 := congrFun (congrFun h2 1) 1
  have c22 := congrFun (congrFun h2 2) 2
  have c01 := congrFun (congrFun h2 0) 1
  have c02 := congrFun (congrFun h2 0) 2
  have c12 := congrFun (congrFun h2 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at c00 c11 c22 c01 c02 c12
  simp only [dot, Fin.sum_univ_three]
  linear_combination d 0 ^ 2 * c00 + d 1 ^ 2 * c11 + d 2 ^ 2 * c22
    + 2 * d 0 * d 1 * c01 + 2 * d 0 * d 2 * c02 + 2 * d 1 * d 2 * c12

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨α0, hα0, A, hA, d, hd, h⟩ := hw
  have hne : α0 * A ≠ 0 := mul_ne_zero hα0.ne' hA
  refine ⟨(α0 * A) ^ 2, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)), ?_⟩
  rintro u v x ⟨hu, hv, hx, huv, hux, hvx⟩
  have key : ∀ n : Fin 3 → ℝ, IsUnit3 n → antipodalSplit w n = α0 * A * dot n d := by
    intro n hn
    unfold antipodalSplit
    rw [h n hn, h (-n) (unit_neg hn), dot_neg_left]
    ring
  rw [key u hu, key v hv, key x hx]
  have P := parseval3 u v x d hu hv hx huv hux hvx
  have hd' : dot d d = 1 := hd
  rw [hd'] at P
  linear_combination (α0 * A) ^ 2 * P

def constWorld : World :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ => (1 / 137 : ℝ), fun _ _ => by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨constWorld, ?_⟩
  rintro ⟨D, hD, hall⟩
  have hf : OrthoFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [IsUnit3, dot, Fin.sum_univ_three]
  have h0 : ∀ n : Fin 3 → ℝ, antipodalSplit constWorld n = 0 := by
    intro n
    simp [antipodalSplit, constWorld]
  have hs := hall _ _ _ hf
  rw [h0, h0, h0] at hs
  norm_num at hs
  linarith
