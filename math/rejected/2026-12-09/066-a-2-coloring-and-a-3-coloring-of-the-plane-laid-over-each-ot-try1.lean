-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Overlaying any 2-coloring and any 3-coloring of the plane, for every positive
distance `d` there are two points at distance `d` agreeing in both colorings. -/
def Result : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (c₁ : Plane → Fin 2) (c₂ : Plane → Fin 3),
    ∃ x y : Plane, dist x y = d ∧ c₁ x = c₁ y ∧ c₂ x = c₂ y

-- @@ Proof
/-- Encoding of a pair (2-color, 3-color) as a single one of 6 colors. -/
def e6 : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv

theorem main : Hypothesis → Result := by
  intro h d hd c₁ c₂
  obtain ⟨x, y, hxy, hc⟩ :=
    h (fun p => e6 (c₁ (d • p), c₂ (d • p)))
  have hc' : (c₁ (d • x), c₂ (d • x)) = (c₁ (d • y), c₂ (d • y)) :=
    e6.injective hc
  have h1 : c₁ (d • x) = c₁ (d • y) := congrArg Prod.fst hc'
  have h2 : c₂ (d • x) = c₂ (d • y) := congrArg Prod.snd hc'
  refine ⟨d • x, d • y, ?_, h1, h2⟩
  rw [dist_smul₀, hxy, Real.norm_eq_abs, abs_of_pos hd, mul_one]

theorem reverse : Result → Hypothesis := by
  intro h c
  obtain ⟨x, y, hxy, h1, h2⟩ :=
    h 1 one_pos (fun p => (e6.symm (c p)).1) (fun p => (e6.symm (c p)).2)
  refine ⟨x, y, hxy, ?_⟩
  apply e6.symm.injective
  exact Prod.ext h1 h2
