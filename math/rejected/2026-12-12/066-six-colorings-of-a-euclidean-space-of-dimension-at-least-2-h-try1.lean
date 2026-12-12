-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- In every real inner product space containing two orthogonal unit vectors
(orthogonality expressed as equal diagonals `‖u + v‖ = ‖u - v‖`), every coloring
with six colors has, for every positive distance `r`, two points at distance
exactly `r` with the same color. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ‖u‖ = 1 → ‖v‖ = 1 → ‖u + v‖ = ‖u - v‖ →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y

-- @@ Proof
lemma norm_comb_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u + v‖ = ‖u - v‖) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have hi : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [huv]
  rw [hu, hv] at h1 h2
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    hu, hv, Real.norm_eq_abs, Real.norm_eq_abs]
  linear_combination (a * b / 2) * (h2 - h1 + hi) + sq_abs a + sq_abs b

theorem main : Hypothesis → Result := by
  intro H E _ _ u v hu hv huv r hr c
  obtain ⟨x, y, hxy, hc⟩ := H (fun p => c (r • (p 0 • u + p 1 • v)))
  refine ⟨r • (x 0 • u + x 1 • v), r • (y 0 • u + y 1 • v), ?_, hc⟩
  have hd : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hk := norm_comb_sq u v hu hv huv (x 0 - y 0) (x 1 - y 1)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hw : x 0 • u + x 1 • v - (y 0 • u + y 1 • v)
      = (x 0 - y 0) • u + (x 1 - y 1) • v := by
    rw [sub_smul, sub_smul]; abel
  rw [hw]
  have hn : ‖(x 0 - y 0) • u + (x 1 - y 1) • v‖ = 1 := by
    have h1 : ‖(x 0 - y 0) • u + (x 1 - y 1) • v‖ ^ 2 = 1 := by
      rw [hk, ← hd, hxy]; norm_num
    have h0 := norm_nonneg ((x 0 - y 0) • u + (x 1 - y 1) • v)
    rw [← Real.sqrt_sq h0, h1, Real.sqrt_one]
  rw [hn, mul_one]
