-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Embedding of the plane into three-space as the plane z = 0. -/
def emb (p : Plane) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![p 0, p 1, 0] : Fin 3 → ℝ)

/-- For every distance r > 0, every 6-coloring of three-dimensional Euclidean space
has two points at distance exactly r with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : EuclideanSpace ℝ (Fin 3) → Fin 6,
    ∃ x y : EuclideanSpace ℝ (Fin 3), dist x y = r ∧ c x = c y

-- @@ Proof
lemma dist_emb (p q : Plane) : dist (emb p) (emb q) = dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [emb]

theorem main : Hypothesis → Result := by
  intro h r hr c
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => c (r • emb p))
  refine ⟨r • emb x, r • emb y, ?_, hc⟩
  rw [dist_smul₀, dist_emb, hxy, Real.norm_of_nonneg hr.le, mul_one]
