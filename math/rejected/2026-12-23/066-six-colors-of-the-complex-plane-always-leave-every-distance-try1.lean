-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every positive distance r, every coloring of the complex plane with six
colors has two points at distance exactly r with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : ℂ → Fin 6, ∃ z w : ℂ, dist z w = r ∧ c z = c w

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h r hr c
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  obtain ⟨x, y, hxy, hc⟩ := h (fun p => c (r • e.symm p))
  refine ⟨r • e.symm x, r • e.symm y, ?_, hc⟩
  rw [dist_smul₀, e.symm.isometry.dist_eq, hxy, Real.norm_of_nonneg hr.le, mul_one]

theorem reverse : Result → Hypothesis := by
  intro h c
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  obtain ⟨z, w, hzw, hc⟩ := h 1 one_pos (fun p => c (e p))
  exact ⟨e z, e w, by rw [e.isometry.dist_eq]; exact hzw, hc⟩
