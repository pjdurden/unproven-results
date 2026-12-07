-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Euclidean three-dimensional space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- For every distance `r > 0`, every coloring of three-dimensional space with six
colors has two points at distance exactly `r` with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : Space3 → Fin 6, ∃ x y : Space3, dist x y = r ∧ c x = c y

-- @@ Proof
/-- The plane embedded in space as the plane `z = 0`. -/
def emb (p : Plane) : Space3 :=
  EuclideanSpace.single 0 (p 0) + EuclideanSpace.single 1 (p 1)

lemma emb_apply0 (p : Plane) : emb p 0 = p 0 := by
  first
  | simp [emb]
  | simp [emb, PiLp.single_apply]
  | simp [emb, EuclideanSpace.single, Pi.single_apply]
  | simp [emb, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]

lemma emb_apply1 (p : Plane) : emb p 1 = p 1 := by
  first
  | simp [emb]
  | simp [emb, PiLp.single_apply]
  | simp [emb, EuclideanSpace.single, Pi.single_apply]
  | simp [emb, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]

lemma emb_apply2 (p : Plane) : emb p 2 = 0 := by
  first
  | simp [emb]
  | simp [emb, PiLp.single_apply]
  | simp [emb, EuclideanSpace.single, Pi.single_apply]
  | simp [emb, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]

lemma dist_emb (p q : Plane) : dist (emb p) (emb q) = dist p q := by
  first
  | (rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three,
        Fin.sum_univ_two, emb_apply0, emb_apply0, emb_apply1, emb_apply1,
        emb_apply2, emb_apply2]
     simp)
  | simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      emb_apply0, emb_apply1, emb_apply2]

theorem main : Hypothesis → Result := by
  intro h r hr c
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => c (r • emb p))
  refine ⟨r • emb x, r • emb y, ?_, hc⟩
  rw [dist_smul₀, dist_emb, hxy, Real.norm_eq_abs, abs_of_pos hr, mul_one]
