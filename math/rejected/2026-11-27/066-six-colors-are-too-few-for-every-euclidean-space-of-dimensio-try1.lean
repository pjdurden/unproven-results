-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Every finite-dimensional real inner product space of dimension at least 2,
colored with six colors, contains two points of the same color at any prescribed
distance `r > 0`. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    2 ≤ Module.finrank ℝ E →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y

-- @@ Proof
lemma key {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (a b : ℝ) :
    ‖a • u + b • v‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have h : ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, huv, hu, hv]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem main : Hypothesis → Result := by
  intro h E _ _ _ hE r hr c
  let b := stdOrthonormalBasis ℝ E
  have hb := b.orthonormal
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h'
    have := congrArg Fin.val h'
    simp [i0, i1] at this
  have hu : ‖b i0‖ = 1 := hb.1 i0
  have hv : ‖b i1‖ = 1 := hb.1 i1
  have huv : inner ℝ (b i0) (b i1) = 0 := hb.2 hne
  let F : Plane → E := fun p => (r * p 0) • b i0 + (r * p 1) • b i1
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => c (F p))
  refine ⟨F x, F y, ?_, hc⟩
  rw [dist_eq_norm]
  have hsub : F x - F y = (r * (x 0 - y 0)) • b i0 + (r * (x 1 - y 1)) • b i1 := by
    simp only [F, mul_sub, sub_smul]
    abel
  rw [hsub, key hu hv huv]
  have hd2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
    have hd := hxy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hd
    have h0 : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by positivity
    have e := Real.sq_sqrt h0
    rw [hd] at e
    linarith
  have hr2 : (r * (x 0 - y 0)) ^ 2 + (r * (x 1 - y 1)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * hd2
  rw [hr2, Real.sqrt_sq hr.le]

theorem reverse : Result → Hypothesis := by
  intro h c
  exact h Plane (by simp) 1 one_pos c
