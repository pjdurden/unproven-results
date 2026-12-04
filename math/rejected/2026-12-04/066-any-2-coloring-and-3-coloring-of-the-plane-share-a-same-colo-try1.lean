-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every distance `r > 0`, any 2-coloring and any 3-coloring of the plane
have two points at distance exactly `r` that agree in both colorings. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (a : Plane → Fin 2) (b : Plane → Fin 3),
    ∃ x y : Plane, dist x y = r ∧ a x = a y ∧ b x = b y

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h r hr a b
  let e : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => e (a (r • p), b (r • p)))
  have hc' : (a (r • x), b (r • x)) = (a (r • y), b (r • y)) := e.injective hc
  refine ⟨r • x, r • y, ?_, ?_, ?_⟩
  · rw [dist_smul₀, hxy, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  · exact congrArg Prod.fst hc'
  · exact congrArg Prod.snd hc'

theorem reverse : Result → Hypothesis := by
  intro h c
  let e : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv
  obtain ⟨x, y, hxy, h1, h2⟩ :=
    h 1 one_pos (fun p => (e.symm (c p)).1) (fun p => (e.symm (c p)).2)
  refine ⟨x, y, hxy, ?_⟩
  apply e.symm.injective
  exact Prod.ext h1 h2
