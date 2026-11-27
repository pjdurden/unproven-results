/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))