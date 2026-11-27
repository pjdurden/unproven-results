-- @@ Hyp
/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))

-- @@ Stmt
/-- For every finite group `G` there is a finite Galois extension `K / ℚ` whose lattice of
intermediate fields is order-isomorphic to the subgroup lattice of `G` with the order reversed. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
        Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h G _ _
  obtain ⟨K, hF, hA, hfd, hgal, ⟨e⟩⟩ := h G
  refine ⟨K, hF, hA, hfd, hgal, ⟨?_⟩⟩
  have step2 : IntermediateField ℚ K ≃o (Subgroup (K ≃ₐ[ℚ] K))ᵒᵈ :=
    IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)
  have step3 : Subgroup (K ≃ₐ[ℚ] K) ≃o Subgroup G := e.symm.mapSubgroup
  have step4 : (Subgroup (K ≃ₐ[ℚ] K))ᵒᵈ ≃o (Subgroup G)ᵒᵈ := step3.dual
  exact step2.trans step4
