-- @@ Hyp
/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))

-- @@ Stmt
/-- For every finite group `G` there is a number field `K` whose lattice of intermediate
fields `ℚ ⊆ L ⊆ K` is order-isomorphic to the subgroup lattice of `G`, reversed. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h G _ _
  obtain ⟨K, _, _, hfd, hgal, ⟨e⟩⟩ := h G
  exact ⟨K, inferInstance, inferInstance, hfd,
    ⟨(IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).trans
      e.symm.mapSubgroup.dual⟩⟩
