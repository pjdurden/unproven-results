-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every scale `r > 0`, no map from the plane into a 6-colourable graph sends
every pair of points at distance `r` to adjacent vertices. -/
def Result : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Colorable 6 →
    ∀ r : ℝ, 0 < r → ∀ f : Plane → V,
      ∃ x y : Plane, dist x y = r ∧ ¬ G.Adj (f x) (f y)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h V G hG r hr f
  obtain ⟨C⟩ := hG
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => C (f (r • p)))
  refine ⟨r • x, r • y, ?_, ?_⟩
  · rw [dist_smul₀, hxy, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  · intro hadj
    exact C.valid hadj hc

theorem reverse : Result → Hypothesis := by
  intro h c
  obtain ⟨x, y, hxy, hn⟩ :=
    h (Fin 6) (⊤ : SimpleGraph (Fin 6)) ⟨SimpleGraph.selfColoring _⟩ 1 one_pos c
  refine ⟨x, y, hxy, ?_⟩
  by_contra hne
  exact hn ((SimpleGraph.top_adj _ _).mpr hne)
