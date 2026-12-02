-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- In every real inner product space containing two perpendicular unit vectors,
every 6-coloring has, at every positive distance r, two points at distance r
with the same color. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ E _ u v = 0 →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y

-- @@ Proof
lemma norm_comb_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv,
    norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]
  ring

theorem main : Hypothesis → Result := by
  intro h E _ _ u v hu hv huv r hr c
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => c (r • (p 0 • u + p 1 • v)))
  refine ⟨r • (x 0 • u + x 1 • v), r • (y 0 • u + y 1 • v), ?_, hc⟩
  have h1 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
    have hd := hxy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
    have hs : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by positivity
    calc (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
        = (Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) ^ 2 := (Real.sq_sqrt hs).symm
      _ = 1 := by
        rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hd
        rw [hd]; norm_num
  have h2 : r • (x 0 • u + x 1 • v) - r • (y 0 • u + y 1 • v)
      = r • ((x 0 - y 0) • u + (x 1 - y 1) • v) := by
    first
      | module
      | (simp only [smul_sub, sub_smul, smul_add]; abel)
  have h3 := norm_comb_sq u v hu hv huv (x 0 - y 0) (x 1 - y 1)
  rw [h1] at h3
  have h4 : ‖(x 0 - y 0) • u + (x 1 - y 1) • v‖ = 1 := by
    have hn := norm_nonneg ((x 0 - y 0) • u + (x 1 - y 1) • v)
    rw [← Real.sqrt_sq hn, h3, Real.sqrt_one]
  rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr, h4, mul_one]
